"""Property tests for `cartographer/render_lean.py` that need no Lean toolchain.

The renderer is a deterministic function of the checked-in `ast-*.json` files (see the
docstring of scripts/check_render.py). These tests check properties of that function on
the real inputs: determinism, shard-invariance of the function set, idempotence of the
lowering passes, lexical bracket balance of the output, and that no function is dropped.
They do NOT check that the output type-checks; that needs Lean.
"""

import copy
import glob
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
RENDER = ROOT / "cartographer" / "render_lean.py"
sys.path.insert(0, str(ROOT / "cartographer"))
import render_lean as R  # noqa: E402
from generator_lowering import lower_generators  # noqa: E402
from python_truth_lowering import lower_truth_conditions  # noqa: E402
from python_truth_values import lower_truth_values  # noqa: E402

MAX_BYTES = 100_000  # small ASTs only: every render is a subprocess
ASTS = sorted(p for p in glob.glob(str(ROOT / "ast-*.json")) if os.path.getsize(p) <= MAX_BYTES)
IDS = [os.path.basename(p)[4:-5] for p in ASTS]


def render(ast, out, module="Prop", *extra):
    env = {k: v for k, v in os.environ.items() if k != "AUTOFORM_SHARD_FUNCTIONS"}
    r = subprocess.run(
        [sys.executable, str(RENDER), ast, str(out), module, *extra],
        capture_output=True,
        text=True,
        env=env,
        timeout=600,
    )
    assert r.returncode == 0, r.stderr
    return Path(out).read_bytes()


def load(ast):
    with open(ast) as fh:
        return json.load(fh)


def defined_names(text):
    """Source names of every `def <id> : Func := { name := "<lit>"` in rendered Lean."""
    return re.findall(r'^def \S+ : Func :=\n  \{ name := ("(?:[^"\\\n]|\\.)*")', text, re.M)


def strip_lean(text):
    """Drop string literals and comments (`--`, nested `/- -/`) from rendered Lean."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        c = text[i]
        two = text[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            assert i < n, "unterminated string literal"
            i += 1
        else:
            out.append(c)
            i += 1
    assert depth == 0, "unterminated block comment"
    return "".join(out)


def balanced(text):
    pairs = {")": "(", "]": "[", "}": "{"}
    stack = []
    for c in strip_lean(text):
        if c in "([{":
            stack.append(c)
        elif c in pairs:
            if not stack or stack.pop() != pairs[c]:
                return False
    return not stack


def test_balance_checker_itself():
    assert balanced('(a [b] {c}) "(" -- )\n /- ( /- ) -/ ( -/ x')
    assert not balanced("(a]")
    assert not balanced("((a)")
    assert not balanced(")(")


@pytest.mark.parametrize("ast", ASTS, ids=IDS)
def test_render_twice_is_byte_identical(ast, tmp_path):
    assert render(ast, tmp_path / "a.lean") == render(ast, tmp_path / "b.lean")


@pytest.mark.parametrize("ast", ASTS, ids=IDS)
def test_sharded_covers_same_functions_as_unsharded(ast, tmp_path):
    plain = render(ast, tmp_path / "Plain.lean")
    sdir = tmp_path / "s"
    sdir.mkdir()
    render(ast, sdir / "Prop.lean", "Prop", "--shard-functions", "2")
    parts = sorted((sdir / "Prop").glob("Part*.lean"))
    want = sorted(defined_names(plain.decode()))
    got = sorted(n for p in parts for n in defined_names(p.read_text()))
    assert got == want
    if len(want) > 2:
        assert parts, "expected a sharded render of %d definitions" % len(want)
    for p in parts:
        assert balanced(p.read_text()), p.name
    assert balanced((sdir / "Prop.lean").read_text())


@pytest.mark.parametrize("ast", ASTS, ids=IDS)
def test_lowering_is_idempotent(ast):
    funcs = load(ast)
    once = lower_generators(copy.deepcopy(funcs))
    assert lower_generators(copy.deepcopy(once)) == once
    if R.infer_dialect(once) == ".python":
        t1 = lower_truth_conditions(copy.deepcopy(once))
        assert lower_truth_conditions(copy.deepcopy(t1)) == t1
        v1 = lower_truth_values(copy.deepcopy(t1))
        assert lower_truth_values(copy.deepcopy(v1)) == v1


@pytest.mark.parametrize("ast", ASTS, ids=IDS)
def test_output_is_balanced_outside_strings_and_comments(ast, tmp_path):
    assert balanced(render(ast, tmp_path / "o.lean").decode())


@pytest.mark.parametrize("ast", ASTS, ids=IDS)
def test_no_function_is_dropped(ast, tmp_path):
    text = render(ast, tmp_path / "o.lean").decode()
    want = [R.lean_str(f["name"]) for f in load(ast)]
    got = defined_names(text)
    for name in want:
        assert name in got, "dropped: %s" % name
    # the program's function list names exactly the defs of the AST's own functions
    listed = re.search(r"funcs := \[\n(.*?)\n\] \}", text, re.S)
    assert listed is not None
    assert len([x for x in listed.group(1).split(",\n") if x.strip()]) == len(want)
