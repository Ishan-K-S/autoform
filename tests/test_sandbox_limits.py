"""Opt-in resource limits for sandboxed commands (AUTOFORM_SANDBOX_MEM_MB / _FSIZE_MB / _NPROC)."""

import json
import os
import subprocess
import sys

import pytest

from conftest import SCRIPTS, load

VARS = ("AUTOFORM_SANDBOX_MEM_MB", "AUTOFORM_SANDBOX_FSIZE_MB", "AUTOFORM_SANDBOX_NPROC")


@pytest.fixture
def sb(monkeypatch):
    for v in VARS + ("AUTOFORM_SANDBOX", "AUTOFORM_SANDBOX_ACTIVE"):
        monkeypatch.delenv(v, raising=False)
    return load(os.path.join(SCRIPTS, "sandbox.py"), "af_sandbox_limits")


def _off(**extra):
    return dict(os.environ, AUTOFORM_SANDBOX="off", **extra)


def test_unset_command_is_unchanged(sb, tmp_path):
    launch = sb.sandboxed(["echo", "hi"], env=_off(), work=tmp_path)
    assert launch.argv == ["echo", "hi"]
    assert "limits" not in launch.record
    assert "limits" not in sb.report(_off())


def test_unset_wrapped_command_has_no_limit_prefix(sb, tmp_path):
    try:
        launch = sb.sandboxed(["echo", "hi"], env=dict(os.environ), work=tmp_path)
    except sb.SandboxUnavailable:
        pytest.skip("no sandbox mechanism on this host")
    assert launch.argv[-2:] == ["echo", "hi"]
    assert sys.executable not in launch.argv
    assert "limits" not in launch.record


def test_set_wraps_command_and_records(sb, tmp_path):
    env = _off(
        AUTOFORM_SANDBOX_MEM_MB="512", AUTOFORM_SANDBOX_FSIZE_MB="7", AUTOFORM_SANDBOX_NPROC="64"
    )
    launch = sb.sandboxed(["echo", "hi"], env=env, work=tmp_path)
    assert launch.argv[0] == sys.executable
    assert launch.argv[-2:] == ["echo", "hi"]
    assert launch.record["limits"] == {"mem_mb": 512, "fsize_mb": 7, "nproc": 64}
    assert sb.report(env)["limits"] == {"mem_mb": 512, "fsize_mb": 7, "nproc": 64}


def test_only_set_limits_recorded(sb, tmp_path):
    launch = sb.sandboxed(["true"], env=_off(AUTOFORM_SANDBOX_FSIZE_MB="3"), work=tmp_path)
    assert launch.record["limits"] == {"fsize_mb": 3}


def test_limits_sit_inside_the_mechanism(sb, tmp_path):
    env = dict(os.environ, AUTOFORM_SANDBOX_NPROC="100")
    try:
        launch = sb.sandboxed(["echo", "hi"], env=env, work=tmp_path)
    except sb.SandboxUnavailable:
        pytest.skip("no sandbox mechanism on this host")
    i = launch.argv.index(sys.executable)
    assert i > 0 and launch.argv[-2:] == ["echo", "hi"]
    assert launch.record["limits"] == {"nproc": 100}


@pytest.mark.parametrize("var", VARS)
@pytest.mark.parametrize("bad", ["0", "-1", "abc", "1.5", "1e3", "+5", "-0"])
def test_invalid_rejected(sb, tmp_path, var, bad):
    with pytest.raises(ValueError) as e:
        sb.sandboxed(["true"], env=_off(**{var: bad}), work=tmp_path)
    assert var in str(e.value)
    with pytest.raises(ValueError):
        sb.report(_off(**{var: bad}))


def test_fsize_limit_is_enforced(sb, tmp_path):
    target = tmp_path / "big"
    code = 'open(%r,"wb").write(b"x"*(3*1024*1024))' % str(target)
    launch = sb.sandboxed(
        [sys.executable, "-c", code], env=_off(AUTOFORM_SANDBOX_FSIZE_MB="1"), work=tmp_path
    )
    proc = launch.run(capture_output=True)
    assert proc.returncode != 0
    assert target.stat().st_size <= 1024 * 1024


def test_limited_command_still_runs_and_passes_args(sb, tmp_path):
    launch = sb.sandboxed(
        [sys.executable, "-c", "import sys;print(sys.argv[1:])", "a b", "c'd"],
        env=_off(AUTOFORM_SANDBOX_FSIZE_MB="50"),
        work=tmp_path,
    )
    proc = launch.run(capture_output=True, text=True)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout.strip() == "['a b', \"c'd\"]"


@pytest.mark.parametrize("blank", ["", "  "])
def test_blank_means_unset(sb, tmp_path, blank):
    launch = sb.sandboxed(["true"], env=_off(AUTOFORM_SANDBOX_MEM_MB=blank), work=tmp_path)
    assert launch.argv == ["true"] and "limits" not in launch.record


def test_exec_failure_reports_nonzero(sb, tmp_path):
    launch = sb.sandboxed(
        ["/nonexistent/cmd"], env=_off(AUTOFORM_SANDBOX_FSIZE_MB="5"), work=tmp_path
    )
    assert launch.run(capture_output=True).returncode == 127
