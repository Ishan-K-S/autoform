"""The C-compiler layout and preprocessor oracles (spec 011 Plan B, T063 and T067-T072).

The unit tests run the oracles on small synthetic trees and need only `cc` (clang).
`test_layout_table_rederives` re-derives at least 200 entries of the committed
`layout/sizeof.json` with a fresh compile of the SQLite tree it was built from; set
AUTOFORM_SQLITE_TREE to that tree (the prepared copy `specs/011-.../tools/measure.sh`
builds, e.g. /tmp/sqlite/measure/tree-remap) to run it.
"""
from __future__ import annotations

import json
import os
import random
import shutil
from pathlib import Path

import pytest
from conftest import load

ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.skipif(shutil.which("cc") is None, reason="needs a C compiler")


def _tree(tmp_path, files):
    for rel, text in files.items():
        p = tmp_path / "tree" / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return tmp_path / "tree"


def test_sizeof_sites_are_evaluated_in_scope(tmp_path):
    lp = load(str(ROOT / "scripts/layout_probe.py"), "layout_probe")
    tree = _tree(tmp_path, {"src/a.c": (
        "#include <stdio.h>\n"
        "typedef struct Cmd { const char *z; int n; double d; } Cmd;\n"
        "static const char *azNames[] = { \"x\", \"yy\", \"zzz\" };\n"
        "static int g = sizeof(azNames);\n"
        "/* sizeof(Cmd) */\n"
        "int f(Cmd *p) { int loc[] = {1,2,3,4,5};\n"
        "  { int azNames = 3; g += sizeof(azNames); }\n"
        "  FILE *fp = 0; return sizeof(*p) + sizeof(loc) + sizeof(*fp); }\n")})
    reqs = [{"kind": "sizeof", "file": "src/a.c", "line": 4, "code": "sizeof(azNames)"},
            {"kind": "sizeof", "file": "src/a.c", "line": 5, "code": "sizeof(Cmd)"},
            {"kind": "sizeof", "file": "src/a.c", "line": 7, "code": "sizeof(azNames)"},
            {"kind": "sizeof", "file": "src/a.c", "line": 8, "code": "sizeof(*p)"},
            {"kind": "sizeof", "file": "src/a.c", "line": 8, "code": "sizeof(loc)"},
            {"kind": "sizeof", "file": "src/a.c", "line": 8, "code": "sizeof(*fp)"}]
    (tmp_path / "r.json").write_text(json.dumps(reqs))
    (tmp_path / "d.txt").write_text("")
    assert lp.main(["x", str(tree), str(tmp_path / "r.json"), str(tmp_path / "o.json"), str(tmp_path / "d.txt")]) == 0
    sites = json.loads((tmp_path / "o.json").read_text())["sites"]
    assert sites["src/a.c:4"] == {"sizeof(azNames)": 24}      # file scope: the global array
    assert sites["src/a.c:7"] == {"sizeof(azNames)": 4}       # the shadowing local, not the global
    assert sites["src/a.c:8"] == {"sizeof(*p)": 24, "sizeof(loc)": 20}
    assert "src/a.c:5" not in sites                            # only in a comment
    # `FILE` exists only in an OS header, which the oracle stubs out: no answer.
    assert "sizeof(*fp)" not in sites["src/a.c:8"]


def test_error_recovery_sizes_are_rejected(tmp_path):
    """clang gives an INVALID struct (a field of unknown type, as when an OS header is
    stubbed out) size 1 and still folds `sizeof`; such values must never be answers."""
    lp = load(str(ROOT / "scripts/layout_probe.py"), "layout_probe")
    tree = _tree(tmp_path, {"src/c.c": (
        "struct Bad { int a; size_t n; long b; };\n"
        "struct Outer { struct Bad x; int y; };\n"
        "struct PtrOnly { struct Bad *p; int y; };\n"
        "typedef struct { unknown_t q; char c; } Anon;\n"
        "int f(struct Bad *pb) { struct Bad arr[3]; return (int)sizeof(*pb) + (int)sizeof(arr); }\n")})
    reqs = [{"kind": "sizeofType", "file": "src/c.c", "type": t} for t in ("Bad", "Outer", "PtrOnly", "Anon")]
    reqs += [{"kind": "sizeof", "file": "src/c.c", "line": 5, "code": c} for c in ("sizeof(*pb)", "sizeof(arr)")]
    (tmp_path / "r.json").write_text(json.dumps(reqs))
    (tmp_path / "d.txt").write_text("")
    lp.main(["x", str(tree), str(tmp_path / "r.json"), str(tmp_path / "o.json"), str(tmp_path / "d.txt")])
    out = json.loads((tmp_path / "o.json").read_text())
    assert out["types"].get("src/c.c", {}) == {"PtrOnly": 16}   # a pointer to it is still 8 bytes
    assert out["sites"] == {}


def test_type_keyed_answers_refuse_function_local_types(tmp_path):
    lp = load(str(ROOT / "scripts/layout_probe.py"), "layout_probe")
    tree = _tree(tmp_path, {"src/b.c": (
        "struct W { int a; char b[3]; struct { long x; int y[4]; } u; };\n"
        "typedef struct T { char c; } T;\n"
        "int h(void) { typedef struct { char q; int r; } T; T t; (void)t; return sizeof(struct W); }\n")})
    reqs = [{"kind": "offsetof", "file": "src/b.c", "type": "W", "path": "u.y[2]"},
            {"kind": "sizeofType", "file": "src/b.c", "type": "W"},
            {"kind": "sizeofType", "file": "src/b.c", "type": "T"},
            {"kind": "sizeofType", "file": "src/b.c", "type": "char*[]"}]
    (tmp_path / "r.json").write_text(json.dumps(reqs))
    (tmp_path / "d.txt").write_text("")
    lp.main(["x", str(tree), str(tmp_path / "r.json"), str(tmp_path / "o.json"), str(tmp_path / "d.txt")])
    out = json.loads((tmp_path / "o.json").read_text())
    assert out["offsets"]["src/b.c"] == {"W|u.y[2]": 24}
    assert out["types"]["src/b.c"] == {"W": 32}   # T is redeclared inside h(): refused
    assert out["_provenance"]["stats"]["type-declared-in-function"] == 1
    assert out["_provenance"]["stats"]["type-string-refused"] == 1


def test_dark_blocks_need_both_configurations(tmp_path):
    po = load(str(ROOT / "scripts/preprocess_oracle.py"), "preprocess_oracle")
    src = ("#define NOOP(x)\n"
           "void a(int v) { if (v) { NOOP(v); } }\n"
           "void b(void) {\n#ifdef NOT_DEFINED\n  b();\n#endif\n}\n"
           "void c(void) {\n#ifdef __GNUC__\n  c();\n#endif\n}\n"
           "void d(int v) { if (v) { d(v - 1); } }\n")
    tree = _tree(tmp_path, {"m.c": src})
    import base64
    def row(line, code):
        return "\t".join(["f", "m.c", str(line), "0", base64.b64encode(code.encode()).decode()])
    blocks = [(2, "{ NOOP(v); }"), (3, "{\n#ifdef NOT_DEFINED\n  b();\n#endif\n}"),
              (8, "{\n#ifdef __GNUC__\n  c();\n#endif\n}"), (13, "{ d(v - 1); }")]
    (tmp_path / "b.tsv").write_text("\n".join(row(l, c) for l, c in blocks) + "\n")
    (tmp_path / "d.txt").write_text("")
    po.batch(tree, tmp_path / "b.tsv", tmp_path / "o.json", [], [])
    got = {k: v["dark"] for k, v in json.loads((tmp_path / "o.json").read_text())["blocks"].items()}
    assert got == {"m.c:2": True, "m.c:3": True,
                   "m.c:8": False,   # dark for the frontend, live for the host compiler
                   "m.c:13": False}


@pytest.mark.skipif(not os.environ.get("AUTOFORM_SQLITE_TREE"), reason="set AUTOFORM_SQLITE_TREE")
def test_layout_table_rederives(tmp_path):
    lp = load(str(ROOT / "scripts/layout_probe.py"), "layout_probe")
    table = json.loads((ROOT / "layout/sizeof.json").read_text())
    reqs = []
    for key, codes in table["sites"].items():
        f, line = key.rsplit(":", 1)
        reqs += [{"kind": "sizeof", "file": f, "line": int(line), "code": c} for c in codes]
    for f, types in table["types"].items():
        reqs += [{"kind": "sizeofType", "file": f, "type": t} for t in types]
    random.Random(11).shuffle(reqs)
    sample = reqs[:max(200, len(reqs) // 4)]
    assert len(sample) >= 200, f"only {len(sample)} entries to re-derive"
    (tmp_path / "r.json").write_text(json.dumps(sample))
    defines = [str(p) for p in table["_provenance"].get("definesFiles", [])]
    (tmp_path / "d.txt").write_text("\n".join(table["_provenance"]["defines"]))
    lp.main(["x", os.environ["AUTOFORM_SQLITE_TREE"], str(tmp_path / "r.json"),
             str(tmp_path / "o.json"), str(tmp_path / "d.txt"), *defines])
    fresh = json.loads((tmp_path / "o.json").read_text())
    # Probes of one file are compiled together, so the set probed can decide whether clang
    # keeps an expression in its AST dump (an erroneous neighbour can drop it), which makes
    # an answer UNVERIFIABLE and therefore absent. It can never make it different.
    missing = 0
    for r in sample:
        if r["kind"] == "sizeof":
            key = f"{r['file']}:{r['line']}"
            got, want = fresh["sites"].get(key, {}).get(r["code"]), table["sites"][key][r["code"]]
        else:
            got, want = fresh["types"].get(r["file"], {}).get(r["type"]), table["types"][r["file"]][r["type"]]
        if got is None:
            missing += 1
        else:
            assert got == want, (r, got, want)
    assert missing <= len(sample) // 100, f"{missing} of {len(sample)} not re-derived"
