#!/usr/bin/env python3
"""Check a C fixture's translation against the compiled C program (spec 011 Plan B).

Usage: scripts/c_fixture_check.py <fixture.c>... [--keep DIR] [--cflags "..."]
Several fixtures run in one Joern parse/export (case function names must be distinct).
--oracle: export once, answer the export's `factRequests` with scripts/layout_probe.py and
scripts/type_probe.py on the fixture tree, then export again with those facts in factsDir.

A fixture is ordinary C plus a `CASES` comment, one call per line:

    /* CASES
    plus_literal()          -> compared with the native result
    plus_var(-7)
    laundering(3) MUST-HOLE -> the Lean run must end in a hole, never a value
    impure(2) REFUSE-OK     -> a hole (static or run-time) or the native value; never another value
    */

Every case function takes integer arguments and returns an integer type. The harness:
  1. compiles the fixture with `cc` and records each case's result (the oracle);
  2. parses it with Joern, exports with `cartographer/export_ast.sc`, renders Lean;
  3. runs each case with `runFunc` (`lake env lean --run`) and compares.
A non-MUST-HOLE case passes only if its function is statically hole-free AND the Lean
value equals the native one. A MUST-HOLE case passes only if Lean yields `.hole`.

--wasm adds the second IR (Autoform/Lang/Wasm, via scripts/formalize_wasm.py): each case
also runs on the Wasm model of the clang-compiled fixture, and the report gives a cross-IR
verdict. The one that matters is CORE-SILENT-WRONG: the core returned a value, the Wasm IR
returned the native value, and the two differ. --wasm-only skips Joern and the core.
Wasm results are compared with the native value as bit patterns of the result's width
(the Wasm type carries no signedness).
Exit 0 if every case passes, 1 otherwise. Needs cc, Joern (JOERN_HOME or ~/joern), lake.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASE = re.compile(r'^\s*([A-Za-z_]\w*)\s*\(([^)]*)\)\s*(MUST-HOLE|REFUSE-OK)?\s*$')


def parse_cases(text):
    m = re.search(r'/\*\s*CASES\s*\n(.*?)\*/', text, re.S)
    if not m:
        sys.exit("fixture has no /* CASES ... */ block")
    cases = []
    for line in m.group(1).splitlines():
        line = line.split('->')[0].rstrip()
        if not line.strip():
            continue
        c = CASE.match(line)
        if not c:
            sys.exit(f"bad CASES line: {line!r}")
        args = [a.strip() for a in c.group(2).split(',') if a.strip()]
        cases.append((c.group(1), [int(a, 0) for a in args], c.group(3) or ""))
    return cases


def run(cmd, cwd, env, timeout=900):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, text=True,
                       capture_output=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(f"{cmd[0]} failed ({p.returncode}):\n{p.stdout[-3000:]}\n{p.stderr[-3000:]}")
    return p.stdout


def holes_of(node):
    out, st = [], [node]
    while st:
        n = st.pop()
        if isinstance(n, dict):
            if n.get('k') in ('hole', 'holeS'):
                out.append(n.get('label'))
            st.extend(n.values())
        elif isinstance(n, list):
            st.extend(n)
    return sorted(set(out))


def main(argv):
    args = list(argv[1:])
    keep = None
    cflags = []
    if '--keep' in args:
        i = args.index('--keep'); keep = Path(args[i + 1]); del args[i:i + 2]
    use_oracle = '--oracle' in args
    if use_oracle:
        args.remove('--oracle')
    wasm_only = '--wasm-only' in args
    if wasm_only:
        args.remove('--wasm-only')
    use_wasm = wasm_only or '--wasm' in args
    if '--wasm' in args:
        args.remove('--wasm')
    if '--cflags' in args:
        i = args.index('--cflags'); cflags = args[i + 1].split(); del args[i:i + 2]
    if not args:
        print(__doc__); return 2
    fixtures = [Path(a).resolve() for a in args]
    cases = []
    for fx in fixtures:
        cases += [(n, a_, m, fx.name) for n, a_, m in parse_cases(fx.read_text())]
    env = dict(os.environ)
    env["PATH"] = os.pathsep.join([str(Path.home() / ".elan/bin"), "/opt/homebrew/bin", env.get("PATH", "")])
    env.setdefault("JAVA_HOME", "/opt/homebrew/opt/openjdk@17")
    env.setdefault("JAVA_OPTS", "-Xmx3g")
    joern = Path(os.environ.get("JOERN_HOME", Path.home() / "joern"))
    if (joern / "joern-cli").is_dir():
        joern /= "joern-cli"

    work = Path(keep) if keep else Path(tempfile.mkdtemp(prefix="cfix-"))
    if keep:
        shutil.rmtree(work, ignore_errors=True)
    (work / "src").mkdir(parents=True)
    for fx in fixtures:
        shutil.copy(fx, work / "src" / fx.name)

    # 1. the oracle: the real compiler, one binary per fixture (fixtures may reuse helper names)
    native_by = {}
    for fx in fixtures:
        mine = [(n, a_) for n, a_, must, f in cases if f == fx.name and must != "MUST-HOLE"]
        main_c = work / f"runner_{fx.stem}.c"
        calls = "\n".join(f'  printf("%lld\\n", (long long){n}({", ".join(f"{a}LL" for a in a_)}));'
                          for n, a_ in mine)
        main_c.write_text(f'#include <stdio.h>\n#include "src/{fx.name}"\nint main(void) {{\n{calls}\n  return 0;\n}}\n')
        run(["cc", "-std=c11", "-O0", "-w", *cflags, main_c, "-o", work / f"native_{fx.stem}"], work, env)
        out = [int(x) for x in run([work / f"native_{fx.stem}"], work, env).split()]
        native_by.update({(fx.name, n, tuple(a_)): v for (n, a_), v in zip(mine, out)})

    wasm_out = run_wasm(fixtures, cases, work, env, cflags) if use_wasm else {}
    if wasm_only:
        ok = report_wasm_only(cases, native_by, wasm_out)
        if not keep:
            shutil.rmtree(work, ignore_errors=True)
        print("PASS" if ok else "FAIL", " ".join(f.name for f in fixtures))
        return 0 if ok else 1

    # 2. Joern -> neutral AST -> Lean
    run([joern / "joern-parse", work / "src", "--language", "C", "--output", work / "cpg.bin"], work, env)
    facts = Path(os.environ.get('AUTOFORM_FACTS_DIR', ROOT))
    def export():
        run([joern / "joern", "--script", ROOT / "cartographer/export_ast.sc", "--param", f"cpgPath={work / 'cpg.bin'}",
             "--param", f"out={work / 'ast.json'}", "--param", "dataModel=lp64",
             "--param", f"factsDir={facts}"], work, env)
    export()
    if use_oracle:
        reqs = json.loads((work / "ast.json.meta.json").read_text()).get("factRequests", [])
        (work / "requests.json").write_text(json.dumps(reqs))
        fx_facts = work / "facts"
        for sub in ("layout", "stubs"):
            if (facts / sub).is_dir():
                shutil.copytree(facts / sub, fx_facts / sub)
        (fx_facts / "layout").mkdir(parents=True, exist_ok=True)
        (work / "nodefs.txt").write_text("")
        print(run([sys.executable, ROOT / "scripts/layout_probe.py", work / "src", work / "requests.json",
                   fx_facts / "layout/sizeof.json", work / "nodefs.txt"], ROOT, env).strip())
        print(run([sys.executable, ROOT / "scripts/type_probe.py", work / "src", work / "requests.json",
                   fx_facts / "layout/types.json", work / "nodefs.txt"], ROOT, env).strip())
        facts = fx_facts
        export()
    funcs = {f["name"]: f for f in json.loads((work / "ast.json").read_text())}
    meta = json.loads((work / "ast.json.meta.json").read_text()) if (work / "ast.json.meta.json").exists() else {}
    model = work / "Fixture.lean"
    run([sys.executable, ROOT / "cartographer/render_lean.py", work / "ast.json", model, "Fixture"], ROOT, env)

    # 3. run each case in Lean
    driver = model.read_text() + "\nopen Autoform.Core Autoform.Generated.Fixture\n\ndef main : IO Unit := do\n"
    for name, a_, _, _ in cases:
        vals = ", ".join(f".int ({a})" for a in a_)
        driver += (f'  match runFunc program 400 "{name}" [{vals}] with\n'
                   f'  | .val (.int n) => IO.println ("int " ++ toString n)\n'
                   f'  | .val (.bool b) => IO.println (if b then "int 1" else "int 0")\n'
                   f'  | .hole h => IO.println ("hole " ++ h)\n'
                   f'  | .outOfFuel => IO.println "fuel"\n'
                   f'  | other => IO.println ("other " ++ (reprStr other).replace "\\n" " ")\n')
    (work / "Check.lean").write_text(driver)
    lean_out = run(["lake", "env", "lean", "--run", work / "Check.lean"], ROOT, env).splitlines()

    ok = True
    for (name, a_, must, fx), got in zip(cases, lean_out):
        static = holes_of(funcs[name]["body"]) if name in funcs else ["<not exported>"]
        call = f"{name}({', '.join(map(str, a_))})"
        if must == "MUST-HOLE":
            good = got.startswith("hole ")
            verdict = "ok (refused)" if good else "UNSOUND: expected a hole"
            detail = got
        elif must == "REFUSE-OK":
            want = native_by[(fx, name, tuple(a_))]
            good = got.startswith("hole ") or got == f"int {want}"
            verdict = ("ok (refused)" if got.startswith("hole ") else "ok") if good else "UNSOUND: wrong value"
            detail = f"lean={got} native={want}"
        else:
            want = native_by[(fx, name, tuple(a_))]
            good = not static and got == f"int {want}"
            verdict = "ok" if good else ("HOLED" if static else "MISMATCH")
            detail = f"lean={got} native={want}" + (f" static-holes={static}" if static else "")
        ok &= good
        if use_wasm:
            want = native_by.get((fx, name, tuple(a_)))
            cross = cross_verdict(got, wasm_out.get((fx, name, tuple(a_)), "missing"), want)
            detail += f" wasm={wasm_out.get((fx, name, tuple(a_)))} [{cross}]"
            ok &= cross != "CORE-SILENT-WRONG"
        print(f"{verdict:24} {fx[:22]:22} {call:34} {detail}")
    if not keep:
        shutil.rmtree(work, ignore_errors=True)
    print("PASS" if ok else "FAIL", " ".join(f.name for f in fixtures))
    return 0 if ok else 1


def run_wasm(fixtures, cases, work, env, cflags):
    """Each fixture through clang -> Wasm -> Lean; returns {(fixture, name, args): line}."""
    sys.path.insert(0, str(ROOT))
    from scripts.formalize_wasm import formalize
    out = {}
    for k, fx in enumerate(fixtures):
        mine = [(n, a_) for n, a_, _, f in cases if f == fx.name]
        name = f"Fx{k}"
        model = work / f"Wasm{name}.lean"
        formalize([fx], model, name, cflags)
        driver = model.read_text() + f"\nopen Autoform.Wasm Autoform.Generated.Wasm.{name}\n\ndef main : IO Unit := do\n"
        for n, a_ in mine:
            vals = ", ".join(f"({a})" for a in a_)
            driver += (f'  match runFunc module 2000000 "{n}" [{vals}] with\n'
                       f'  | .val [v] => IO.println ("bits " ++ toString v.width ++ " " ++ toString v.bits)\n'
                       f'  | .val _ => IO.println "other multi-value"\n'
                       f'  | .trap r => IO.println ("trap " ++ r)\n'
                       f'  | .hole h => IO.println ("hole " ++ h)\n'
                       f'  | .outOfFuel => IO.println "fuel"\n')
        check = work / f"CheckWasm{name}.lean"
        check.write_text(driver)
        lines = run(["lake", "env", "lean", "--run", check], ROOT, env).splitlines()
        out.update({(fx.name, n, tuple(a_)): line for (n, a_), line in zip(mine, lines)})
    return out


def wasm_matches(line, want):
    """A Wasm result equals the native value if their bit patterns agree at its width."""
    if want is None or not line.startswith("bits "):
        return False
    _, w, b = line.split()
    return int(b) == want % (1 << int(w))


def cross_verdict(core, wasm, want):
    core_val = core.startswith("int ")
    core_ok = core_val and want is not None and core == f"int {want}"
    wasm_ok = wasm_matches(wasm, want)
    if core_val and not core_ok and wasm_ok:
        return "CORE-SILENT-WRONG"
    if core_ok and wasm_ok:
        return "agree"
    if core_ok:
        return "core-only" if not wasm.startswith("bits ") else "WASM-DIFFERS"
    if wasm_ok:
        return "wasm-covers-core-hole"
    if wasm.startswith("bits ") and want is not None:
        return "WASM-DIFFERS"
    if wasm.startswith("bits ") and not core_val:
        # no native oracle (MUST-HOLE): C leaves it undefined, clang picked a value
        return "core-refuses-ub;clang-picked-value"
    return "both-refused"


def report_wasm_only(cases, native_by, wasm_out):
    ok = True
    for name, a_, must, fx in cases:
        got = wasm_out.get((fx, name, tuple(a_)), "missing")
        call = f"{name}({', '.join(map(str, a_))})"
        want = native_by.get((fx, name, tuple(a_)))
        if must == "MUST-HOLE":
            # The core must refuse these; clang gives them some meaning, so the Wasm
            # IR is allowed any outcome. Reported, never a failure.
            verdict, good = "info (core must refuse)", True
        elif wasm_matches(got, want):
            verdict, good = "ok", True
        elif got.startswith("bits "):
            verdict, good = "WASM-DIFFERS", False
        else:
            verdict, good = "refused", True
        ok &= good
        print(f"{verdict:24} {fx[:22]:22} {call:34} wasm={got} native={want}")
    return ok


if __name__ == "__main__":
    sys.exit(main(sys.argv))
