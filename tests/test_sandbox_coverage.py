"""Every process that runs or compiles code under test is launched through
`sandbox.sandboxed`; none is spawned with a bare `subprocess` call.

`scripts/sandbox.py` promises one confinement layer for all subject processes. The wasm
backend's `node` call and the native C backend's `cc`/`c++` compiles (which run the
subject's preprocessor and `#include`s) used to call `subprocess.run` directly. These
tests replace `sandbox.sandboxed` with a recorder that returns a marked argv, and
`subprocess.run`/`Popen` with a fake that fails on any argv lacking the mark.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from conftest import SCRIPTS, load

MARK = "/sandbox-mark"


@pytest.fixture
def spy(monkeypatch):
    """Returns (launched, bare): the `sandboxed` calls, and argvs spawned without it."""
    sys.path.insert(0, SCRIPTS)
    import sandbox

    launched, bare = [], []

    def fake_sandboxed(cmd, *, cwd=None, env=None, work, writable=(), read_only=()):
        launched.append(dict(cmd=[str(a) for a in cmd], work=Path(work), writable=list(writable)))
        return sandbox.Launch([MARK] + [str(a) for a in cmd], cwd, dict(os.environ), {})

    def fake_run(argv, *args, **kwargs):
        argv = [str(a) for a in argv]
        if argv[0] != MARK:
            bare.append(argv)
        return subprocess.CompletedProcess(argv, 1, stdout="", stderr="fake")

    def fake_popen(argv, *args, **kwargs):
        bare.append([str(a) for a in argv])
        raise OSError("blocked by test")

    monkeypatch.setattr(sandbox, "sandboxed", fake_sandboxed)
    monkeypatch.setattr(
        sandbox, "report", lambda environ=None: {"mechanism": "fake", "enforced": True}
    )
    monkeypatch.setattr(subprocess, "run", fake_run)
    monkeypatch.setattr(subprocess, "Popen", fake_popen)
    sandbox._probe.cache_clear()  # a probe run under the fakes must not outlive them
    yield launched, bare
    monkeypatch.undo()
    sandbox._probe.cache_clear()


def test_wasm_node_invocation_is_sandboxed(spy, tmp_path):
    launched, bare = spy
    wb = load(os.path.join(SCRIPTS, "wasm_backend.py"), "af_wasm_backend_cov")
    caller = wb.WasmCaller(str(tmp_path / "m.wasm"), {"node": "node"}, str(tmp_path), timeout=1)
    caller.run([{"id": 1, "name": "f", "args": []}])
    assert bare == [], "wasm node spawned without sandbox.sandboxed: %r" % bare
    assert launched and launched[0]["cmd"][0] == "node"
    assert launched[0]["work"] == tmp_path


def _compile(tmp_path, files, funcs):
    native = load(os.path.join(SCRIPTS, "native_c.py"), "af_native_c_cov")
    source = tmp_path / "src"
    source.mkdir()
    for name, text in files.items():
        (source / name).write_text(text)
    work = tmp_path / "work"
    try:
        native.compile_sources(source, funcs, work)
    except Exception:
        pass  # the fake compiler fails; only how it was launched matters here
    return work


def _fn(name, file):
    return dict(
        name=name,
        sourceName=name,
        file=file,
        params=["x"],
        paramIntegerTypes=["i32"],
        returnIntegerType="i32",
    )


def test_cc_compile_is_sandboxed(spy, tmp_path):
    launched, bare = spy
    work = _compile(tmp_path, {"m.c": "int f(int x) { return x; }\n"}, [_fn("f", "m.c")])
    assert bare == [], "cc spawned without sandbox.sandboxed: %r" % bare
    assert launched, "no compile went through sandbox.sandboxed"
    for call in launched:
        assert call["cmd"][0] in ("cc", "c++")
        assert call["work"].resolve() == work.resolve()


def test_cpp_syntax_check_is_sandboxed(spy, tmp_path):
    launched, bare = spy
    f = dict(
        name="n.f:int(int)",
        sourceName="f",
        file="m.cc",
        params=["a0"],
        paramTypes=["int"],
        paramIntegerTypes=["i32"],
        returnType="int",
        returnIntegerType="i32",
    )
    _compile(tmp_path, {"m.cc": "namespace n { int f(int x) { return x; } }\n"}, [f])
    assert bare == [], "c++ spawned without sandbox.sandboxed: %r" % bare
    assert any("-fsyntax-only" in c["cmd"] for c in launched)


def test_wasm_behaviour_unchanged_with_policy_off(tmp_path, monkeypatch):
    """With `AUTOFORM_SANDBOX=off` the runner is exec'd plainly and its lines are parsed."""
    fake = tmp_path / "fakenode"
    fake.write_text('#!/bin/sh\necho \'{"id": 1, "status": "ok", "value": 7}\'\n')
    fake.chmod(0o755)
    monkeypatch.setenv("AUTOFORM_SANDBOX", "off")
    wb = load(os.path.join(SCRIPTS, "wasm_backend.py"), "af_wasm_backend_off")
    caller = wb.WasmCaller(str(tmp_path / "m.wasm"), {"node": str(fake)}, str(tmp_path), timeout=5)
    got = caller.run([{"id": 1, "name": "f", "args": []}])
    assert got == {1: {"id": 1, "status": "ok", "value": 7}}


def test_cc_really_compiles_under_the_sandbox(tmp_path, monkeypatch):
    """The writable set (work only) is enough for a real cc to read system headers and
    write its object and dependency file; skipped where no mechanism confines."""
    if not shutil.which("cc"):
        pytest.skip("C compiler unavailable")
    sys.path.insert(0, SCRIPTS)
    import sandbox

    monkeypatch.delenv("AUTOFORM_SANDBOX", raising=False)
    sandbox._probe.cache_clear()
    mechanism, why = sandbox.detect()
    if mechanism is None:
        pytest.skip(why)
    native = load(os.path.join(SCRIPTS, "native_c.py"), "af_native_c_real")
    source = tmp_path / "src"
    source.mkdir()
    (source / "m.c").write_text("#include <stdint.h>\nint32_t f(int32_t x) { return x + 1; }\n")
    library = native.compile_sources(source, [_fn("f", "m.c")], tmp_path / "work")
    assert library.info["combined_build"]["exit_code"] == 0, library.info["combined_build"]
    assert library(_fn("f", "m.c"))(1) == 2
    assert not any(p.name == "leak" for p in tmp_path.rglob("*"))
