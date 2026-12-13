"""Tests for scripts/conformance_coverage.py (schema: scripts/differential.py:5593 writes
agree/total/divergences/inconclusive; :5431 builds inconclusive_detail keys "fn: label")."""

import json
import os
import subprocess
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "scripts", "conformance_coverage.py")


def run(tmp_path, data, *args, raw=None):
    p = tmp_path / "conformance.json"
    p.write_text(raw if raw is not None else json.dumps(data))
    r = subprocess.run([sys.executable, SCRIPT, str(p), *args], capture_output=True, text=True)
    return r


def sample(**kw):
    d = {
        "agree": 70,
        "total": 80,
        "divergences": 10,
        "inconclusive": 20,
        "inconclusive_detail": {"f: hole:x": 5, "g: hole:y": 5, "h: outOfFuel": 10},
        "by_origin": {"random": {"agree": 70, "diverge": 10, "incon": 20}},
    }
    d.update(kw)
    return d


def test_counts_and_shares(tmp_path):
    r = run(tmp_path, sample(), "--json")
    assert r.returncode == 0, r.stderr
    out = json.loads(r.stdout)
    assert out["agree"] == 70 and out["divergences"] == 10 and out["inconclusive"] == 20
    assert out["cases"] == 100
    assert out["share"]["inconclusive"] == pytest.approx(0.2)
    assert out["inconclusive_by_reason"]["hole"]["count"] == 10
    assert out["inconclusive_by_reason"]["outOfFuel"]["share_of_inconclusive"] == 0.5


def test_text_output(tmp_path):
    r = run(tmp_path, sample())
    assert r.returncode == 0
    assert "agree" in r.stdout and "hole" in r.stdout and "20.0%" in r.stdout


def test_gate_inconclusive(tmp_path):
    assert run(tmp_path, sample(), "--max-inconclusive-pct", "20").returncode == 0
    r = run(tmp_path, sample(), "--max-inconclusive-pct", "19.9")
    assert r.returncode == 1 and "inconclusive" in r.stderr


def test_gate_divergences(tmp_path):
    assert run(tmp_path, sample(), "--max-divergences", "10").returncode == 0
    assert run(tmp_path, sample(), "--max-divergences", "9").returncode == 1


def test_total_zero(tmp_path):
    d = {"agree": 0, "total": 0, "divergences": 0, "inconclusive": 0, "rate": "n/a"}
    r = run(tmp_path, d)
    assert r.returncode == 0 and "n/a" in r.stdout
    # an empty measurement must not satisfy an inconclusive-rate gate
    assert run(tmp_path, d, "--max-inconclusive-pct", "50").returncode == 1
    assert run(tmp_path, d, "--max-divergences", "0").returncode == 0
    out = json.loads(run(tmp_path, d, "--json").stdout)
    assert out["share"]["inconclusive"] is None


def test_missing_detail_is_unattributed(tmp_path):
    d = sample()
    del d["inconclusive_detail"]
    out = json.loads(run(tmp_path, d, "--json").stdout)
    assert out["inconclusive_by_reason"]["unattributed"]["count"] == 20


def test_partial_detail_remainder(tmp_path):
    out = json.loads(run(tmp_path, sample(inconclusive=25), "--json").stdout)
    assert out["inconclusive_by_reason"]["unattributed"]["count"] == 5


def test_detail_exceeds_inconclusive_is_error(tmp_path):
    assert run(tmp_path, sample(inconclusive=3)).returncode == 2


@pytest.mark.parametrize("missing", ["agree", "divergences", "inconclusive"])
def test_missing_field(tmp_path, missing):
    d = sample()
    del d[missing]
    r = run(tmp_path, d)
    assert r.returncode == 2 and missing in r.stderr


@pytest.mark.parametrize("bad", ["x", -1, 1.5, True, None])
def test_bad_count(tmp_path, bad):
    assert run(tmp_path, sample(agree=bad)).returncode == 2


@pytest.mark.parametrize("raw", ["", "   ", "{not json", "[]", "null", "42"])
def test_malformed_or_empty(tmp_path, raw):
    r = run(tmp_path, None, raw=raw)
    assert r.returncode == 2 and r.stderr.strip()


def test_missing_file(tmp_path):
    r = subprocess.run(
        [sys.executable, SCRIPT, str(tmp_path / "nope.json")], capture_output=True, text=True
    )
    assert r.returncode == 2


def test_refused_run(tmp_path):
    d = {
        "status": "REFUSED: no sandbox",
        "agree": 0,
        "total": 0,
        "divergences": 0,
        "inconclusive": 0,
        "rate": "n/a",
    }
    r = run(tmp_path, d)
    assert r.returncode == 2 and "REFUSED" in r.stderr


def test_label_head_and_function_with_colon(tmp_path):
    d = sample(inconclusive=3, inconclusive_detail={"a.py:<module>.f: mcall:upper:non-object": 3})
    out = json.loads(run(tmp_path, d, "--json").stdout)
    assert out["inconclusive_by_reason"]["mcall"]["count"] == 3
