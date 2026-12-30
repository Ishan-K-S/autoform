"""The second IR's frontend: clang -> wasm64 object -> relocated Autoform.Wasm module.

These check the decoder and relocation step without Lean. The semantics itself is
checked by the `#guard`s in Autoform/Lang/Wasm/Properties.lean (part of `lake build`),
and end to end against native C by `scripts/c_fixture_check.py --wasm-only`.
"""
import json
import sys
import tempfile
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import formalize_wasm as fw  # noqa: E402

CLANG = fw.find_clang()
needs_clang = pytest.mark.skipif(CLANG is None, reason="no clang with a wasm64 target")


def ir_of(source: str):
    with tempfile.TemporaryDirectory() as d:
        src = Path(d) / "t.c"
        src.write_text(source)
        return fw.formalize([src], Path(d) / "T.lean", "T", clang=CLANG)


def func(ir, name):
    return next(f for f in ir["funcs"] if f["name"] == name)


@needs_clang
def test_fixture_functions_are_hole_free():
    with tempfile.TemporaryDirectory() as d:
        ir = fw.formalize([ROOT / "tests/fixtures/bytes/walk.c"], Path(d) / "W.lean", "W", clang=CLANG)
    assert ir["memory64"] is True
    assert ir["holes"] and all(h == [] for h in ir["holes"].values())
    assert not ir["taint"]


@needs_clang
def test_extern_data_is_a_hole_not_an_address():
    ir = ir_of("extern int elsewhere; int read_it(void) { return elsewhere; }")
    assert ir["holes"]["read_it"] == ["extern-data:elsewhere"]


@needs_clang
def test_float_arithmetic_is_a_hole():
    ir = ir_of("int f(int x) { double d = x; return (int)(d * 2.0); }")
    assert any(h.startswith("float:") for h in ir["holes"]["f"])


@needs_clang
def test_data_is_laid_out_above_the_null_page():
    ir = ir_of('static const char s[] = "abc"; int g(int i) { return s[i]; }')
    assert ir["nullGuard"] == fw.DATA_BASE
    assert ir["data"] and min(seg["offset"] for seg in ir["data"]) >= fw.DATA_BASE
    seg = next(seg for seg in ir["data"] if seg["bytes"][:4] == [97, 98, 99, 0])
    # clang folds the address into a const or a load's offset; either way it must be the
    # relocated address, not the object's provisional 0
    used = [i.get("bits", i.get("offset")) for i in func(ir, "g")["body"] if i["k"] in ("const", "load")]
    assert seg["offset"] in used


@needs_clang
def test_function_pointers_get_table_slots_and_slot_zero_is_null():
    ir = ir_of("static int a(int x){return x;} int (*p)(int) = a; int call(int x){return p(x);}")
    assert ir["table"][0] is None
    assert any(t is not None for t in ir["table"][1:])


@needs_clang
def test_imports_are_named_and_stack_pointer_is_initialised():
    ir = ir_of("void *malloc(unsigned long); long m(int n) { char b[8]; b[0] = (char)n; "
               "return (long)malloc(8) + b[0]; }")
    assert any(f.get("import") == "env.malloc" for f in ir["funcs"])
    sp = [g for g in ir["globals"] if g["bits"] > fw.DATA_BASE]
    assert sp, "the imported __stack_pointer gets the top of the shadow stack"


def test_padded_leb_roundtrip():
    buf = bytearray(10)
    fw.write_padded_uleb(buf, 0, 300, 5)
    assert fw.Reader(bytes(buf)).u() == 300
    fw.write_padded_sleb(buf, 0, -5, 10)
    assert fw.Reader(bytes(buf)).s(64) == -5
    with pytest.raises(fw.DecodeError):
        fw.write_padded_uleb(buf, 0, 1 << 40, 5)


def test_not_wasm_is_rejected():
    with pytest.raises(fw.DecodeError):
        fw.read_sections(b"\x7fELF" + bytes(8))
