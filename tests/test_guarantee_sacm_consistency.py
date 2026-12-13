"""sacm.py cross-checks guarantee.json (scripts/guarantee.py emit) against its own G1.

A disagreement is recorded as a defeater plus an assumption and printed in the markdown;
no status is changed, and without guarantee.json the case is byte-for-byte what it was.
"""

import json
from pathlib import Path

from conftest import SCRIPTS, load

AST = [dict(name="f", body=dict(k="ret", e=dict(k="lit", v=1)))]


def build(root: Path, guarantee=None, raw=None):
    root.mkdir(parents=True, exist_ok=True)
    (root / "ast-Check.json").write_text(json.dumps(AST))
    if guarantee is not None:
        (root / "guarantee.json").write_text(json.dumps(guarantee))
    if raw is not None:
        (root / "guarantee.json").write_text(raw)
    sacm = load(str(Path(SCRIPTS) / "sacm.py"), "af_sacm_guarantee")
    case, meta, paths, present = build_case(sacm, root)
    return sacm, case, meta


def build_case(sacm, root):
    return sacm.build_case("Check", str(root))


def ids(case):
    return {n["id"] for n in case.claims} | {a["id"] for a in case.assumptions}


def test_absent_guarantee_changes_nothing(tmp_path):
    sacm, case, meta = build(tmp_path)
    assert "D.guarantee" not in ids(case)
    assert "guarantee" not in meta
    assert "guarantee" not in meta["artifactsMissing"]
    assert "guarantee.json" not in sacm.render_markdown(case, meta)


def test_verified_scoped_but_g1_not_supported_is_a_defeater(tmp_path):
    sacm, case, meta = build(tmp_path, dict(status="verified_scoped"))
    g1 = next(n for n in case.claims if n["id"] == "G1")
    assert g1["status"] != "SUPPORTED"
    assert "D.guarantee" in ids(case) and "A.guarantee" in ids(case)
    assert ("D.guarantee", "G1", "COUNTERS") in {
        (l["source"], l["target"], l["type"]) for l in case.links
    }
    assert meta["guarantee"]["status"] == "verified_scoped"
    assert meta["guarantee"]["consistent"] is False
    md = sacm.render_markdown(case, meta)
    assert "guarantee.json" in md and "verified_scoped" in md and "D.guarantee" in md
    # G1 status itself is untouched.
    base = build(tmp_path / "base")[1]
    assert next(n for n in base.claims if n["id"] == "G1")["status"] == g1["status"]


def test_unverified_guarantee_and_non_supported_g1_agree(tmp_path):
    sacm, case, meta = build(tmp_path, dict(status="unverified"))
    assert "D.guarantee" not in ids(case)
    assert meta["guarantee"]["consistent"] is True


def test_reverse_disagreement(tmp_path):
    sacm = load(str(Path(SCRIPTS) / "sacm.py"), "af_sacm_guarantee2")
    assert sacm.guarantee_disagreement("SUPPORTED", "unverified")
    assert sacm.guarantee_disagreement("SUPPORTED", "verified_scoped") is None
    assert sacm.guarantee_disagreement("WEAK", "unverified") is None
    assert sacm.guarantee_disagreement("UNSUPPORTED", "verified_scoped")


def test_unreadable_guarantee_is_recorded(tmp_path):
    for raw in ("{not json", "[]", json.dumps({"status": 3})):
        sacm, case, meta = build(tmp_path / str(abs(hash(raw))), raw=raw)
        assert "D.guarantee" in ids(case)
        assert meta["guarantee"]["status"] is None


def test_exit_code_unchanged(tmp_path):
    sacm = load(str(Path(SCRIPTS) / "sacm.py"), "af_sacm_guarantee3")
    root = tmp_path / "r"
    build(root, dict(status="verified_scoped"))
    assert sacm.main(["--module", "Check", "--root", str(root), "--quiet"]) == 1
