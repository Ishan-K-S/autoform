#!/usr/bin/env python3
"""conformance_coverage.py -- how much of a conformance.json is agreement, divergence, or
INCONCLUSIVE, overall and by reason, with CI gates.

Schema (scripts/differential.py): `agree`, `divergences`, `inconclusive` are case counts;
`total` is agree + divergences ONLY (it excludes inconclusive); `inconclusive_detail` maps
"<function>: <label>" to a count and the reason is the label up to its first ':';
`by_origin` maps an origin to {agree, diverge, incon}.  Shares here use
cases = agree + divergences + inconclusive as the denominator.

Usage:  conformance_coverage.py [FILE] [--max-inconclusive-pct P] [--max-divergences N] [--json]
Exit:   0 ok; 1 a gate was exceeded; 2 input missing, empty, malformed or REFUSED.
An empty measurement (0 cases) fails --max-inconclusive-pct: it proves nothing.
"""

from __future__ import annotations
import argparse, json, sys


class BadInput(Exception):
    pass


def _count(d, key):
    if key not in d:
        raise BadInput("missing required field %r" % key)
    v = d[key]
    if isinstance(v, bool) or not isinstance(v, int) or v < 0:
        raise BadInput("field %r must be a non-negative integer, got %r" % (key, v))
    return v


def _share(n, d):
    return n / d if d else None


def analyze(d):
    if not isinstance(d, dict):
        raise BadInput("top level must be a JSON object, got %s" % type(d).__name__)
    status = d.get("status")
    if isinstance(status, str) and status.startswith("REFUSED"):
        raise BadInput("run was %s; it measured nothing" % status)
    agree, div, inc = _count(d, "agree"), _count(d, "divergences"), _count(d, "inconclusive")
    cases = agree + div + inc
    reasons = {}
    detail = d.get("inconclusive_detail", {})
    if not isinstance(detail, dict):
        raise BadInput("'inconclusive_detail' must be an object")
    for k, v in detail.items():
        if isinstance(v, bool) or not isinstance(v, int) or v < 0:
            raise BadInput("inconclusive_detail[%r] must be a non-negative integer" % k)
        label = k.split(": ", 1)[-1]
        r = label.split(":")[0].strip() or "unlabelled"
        reasons[r] = reasons.get(r, 0) + v
    attributed = sum(reasons.values())
    if attributed > inc:
        raise BadInput("inconclusive_detail sums to %d but inconclusive is %d" % (attributed, inc))
    if attributed < inc:
        reasons["unattributed"] = reasons.get("unattributed", 0) + inc - attributed
    by_reason = {
        r: {"count": n, "share_of_inconclusive": _share(n, inc), "share_of_cases": _share(n, cases)}
        for r, n in sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))
    }
    origins = {}
    bo = d.get("by_origin", {})
    if isinstance(bo, dict):
        for o, b in bo.items():
            if isinstance(b, dict) and all(
                isinstance(b.get(x, 0), int) for x in ("agree", "diverge", "incon")
            ):
                origins[o] = {
                    "agree": b.get("agree", 0),
                    "diverge": b.get("diverge", 0),
                    "inconclusive": b.get("incon", 0),
                }
    return {
        "agree": agree,
        "divergences": div,
        "inconclusive": inc,
        "cases": cases,
        "reported_total": d.get("total"),
        "share": {
            "agree": _share(agree, cases),
            "divergences": _share(div, cases),
            "inconclusive": _share(inc, cases),
        },
        "inconclusive_by_reason": by_reason,
        "by_origin": origins,
    }


def _pct(x):
    return "n/a" if x is None else "%.1f%%" % (100 * x)


def render(r):
    out = ["cases: %d (agree + divergences + inconclusive)" % r["cases"]]
    for k, label in (
        ("agree", "agree"),
        ("divergences", "diverge"),
        ("inconclusive", "inconclusive"),
    ):
        out.append("  %-13s %6d  %7s" % (label, r[k], _pct(r["share"][k])))
    if r["inconclusive_by_reason"]:
        out.append("inconclusive by reason:")
        for k, v in r["inconclusive_by_reason"].items():
            out.append(
                "  %-30s %6d  %7s of inconclusive  %7s of cases"
                % (k, v["count"], _pct(v["share_of_inconclusive"]), _pct(v["share_of_cases"]))
            )
    if r["by_origin"]:
        out.append("by origin:")
        for o, b in sorted(r["by_origin"].items()):
            n = b["agree"] + b["diverge"] + b["inconclusive"]
            out.append(
                "  %-13s agree %d, diverge %d, inconclusive %d (%s inconclusive)"
                % (
                    o,
                    b["agree"],
                    b["diverge"],
                    b["inconclusive"],
                    _pct(_share(b["inconclusive"], n)),
                )
            )
    return "\n".join(out)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("file", nargs="?", default="conformance.json")
    ap.add_argument("--max-inconclusive-pct", type=float, default=None)
    ap.add_argument("--max-divergences", type=int, default=None)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        try:
            with open(a.file, encoding="utf-8") as fh:
                text = fh.read()
        except (OSError, UnicodeDecodeError) as e:
            raise BadInput("cannot read %s: %s" % (a.file, e))
        if not text.strip():
            raise BadInput("%s is empty" % a.file)
        try:
            data = json.loads(text)
        except ValueError as e:
            raise BadInput("%s is not valid JSON: %s" % (a.file, e))
        r = analyze(data)
    except BadInput as e:
        print("conformance_coverage: error: %s" % e, file=sys.stderr)
        return 2
    failures = []
    if a.max_inconclusive_pct is not None:
        if r["cases"] == 0:
            failures.append("no cases were measured; cannot satisfy --max-inconclusive-pct")
        elif 100 * r["inconclusive"] / r["cases"] > a.max_inconclusive_pct:
            failures.append(
                "inconclusive %s exceeds --max-inconclusive-pct %g"
                % (_pct(r["share"]["inconclusive"]), a.max_inconclusive_pct)
            )
    if a.max_divergences is not None and r["divergences"] > a.max_divergences:
        failures.append(
            "divergences %d exceeds --max-divergences %d" % (r["divergences"], a.max_divergences)
        )
    r["gates"] = {"passed": not failures, "failures": failures}
    print(json.dumps(r, indent=1) if a.json else render(r))
    for f in failures:
        print("conformance_coverage: GATE FAILED: %s" % f, file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
