#!/usr/bin/env python3
"""No-regression sweep (spec 011, FR-009).

Given a frozen list of function names that were hole-free at baseline and a
per-function hole map (name -> sorted distinct hole labels, `[]` = hole-free, the
format of function-holes-<Module>.json), report every frozen function that is now
holed or missing. Exits non-zero if any regressed.

Usage:
    python3 scripts/regression_sweep.py frozen-hole-free.txt function-holes-Sqlite.json
    python3 scripts/regression_sweep.py frozen.txt function-holes.json --json
    python3 scripts/regression_sweep.py frozen.txt function-holes.json --exceptions frozen-exceptions.txt
    python3 scripts/regression_sweep.py frozen.txt function-holes.json --universe universe.txt
--exceptions FILE: names (one per line) that were deliberately removed from the frozen set
because their old hole-free status rested on an unsound assumption; they are reported
separately and do not fail the sweep.
--universe FILE: the baseline's full function set (one name per line). The sweep fails if
the new map's function set differs from it in either direction: a changed universe moves
the denominator, so hole-free counts are no longer comparable (spec 011 research §23).
The frozen file has one function name per line ('#' lines and blanks ignored).
This checks hole-freedom only; output-equivalence (FR-009's second half) is checked
by the fixture differential tests.
"""
import json
import sys


def load_frozen(path):
    with open(path) as f:
        return [l.strip() for l in f if l.strip() and not l.startswith("#")]


def sweep(frozen, holes):
    """-> (regressed: {name: labels}, missing: [name])"""
    regressed, missing = {}, []
    for name in frozen:
        if name not in holes:
            missing.append(name)
        elif holes[name]:
            regressed[name] = holes[name]
    return regressed, missing


def main(argv):
    argv = list(argv)
    exceptions = set()
    if "--exceptions" in argv:
        i = argv.index("--exceptions")
        exceptions = set(load_frozen(argv[i + 1]))
        del argv[i:i + 2]
    universe = None
    if "--universe" in argv:
        i = argv.index("--universe")
        universe = set(load_frozen(argv[i + 1]))
        del argv[i:i + 2]
    args = [a for a in argv[1:] if not a.startswith("--")]
    if len(args) != 2:
        print(__doc__)
        return 2
    frozen = [n for n in load_frozen(args[0]) if n not in exceptions]
    holes = json.load(open(args[1]))
    regressed, missing = sweep(frozen, holes)
    gone, new = (sorted(universe - set(holes)), sorted(set(holes) - universe)) if universe is not None else ([], [])
    free = sum(1 for v in holes.values() if not v)
    if "--json" in argv:
        print(json.dumps({"frozen": len(frozen), "regressed": regressed, "missing": missing,
                          "functions": len(holes), "holeFree": free,
                          "universeGone": gone, "universeNew": new}, indent=2))
    else:
        print(f"{len(frozen)} frozen ({len(exceptions)} exceptions excluded); {len(regressed)} regressed; {len(missing)} missing")
        print(f"now {free} / {len(holes)} hole-free")
        if universe is not None:
            print(f"universe: {len(universe)} baseline functions; {len(gone)} gone, {len(new)} new"
                  + ("" if gone or new else " (unchanged)"))
        for n, labels in sorted(regressed.items())[:50]:
            print(f"  REGRESSED {n}: {', '.join(labels)}")
        for n in missing[:50]:
            print(f"  MISSING   {n}")
        for n in gone[:20]:
            print(f"  UNIVERSE- {n}")
        for n in new[:20]:
            print(f"  UNIVERSE+ {n}")
    return 1 if regressed or missing or gone or new else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
