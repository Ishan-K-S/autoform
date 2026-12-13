#!/usr/bin/env python3
"""check_wiring.py -- is everything in the tree actually connected to something?

A Lean module nobody imports is never elaborated: `lake build` stays green while its
theorems are not checked.  A script nobody calls, tests, or documents rots unseen.  This
fails, with a list, when either exists.

  LEAN     every `Autoform/**/*.lean` module (except Autoform/Generated, Autoform/SpecsGen,
           and anything under .lake) must be imported by some other Lean file, unless it
           is one of the roots Autoform (Autoform.lean), Autoform.CI, Autoform.Runtime.
           `import` lines inside `--` and `/- -/` comments do not count.
  SCRIPTS  every entry in scripts/ must be referenced by name from src/, scripts/ (other
           files), cartographer/, autoform.sh, assure.sh, action.yml, .github/ or tests/,
           or appear as a backticked entry in docs/tools.md.  For a .py file an
           `import stem` / `from stem import` / `scripts.stem` also counts.  A directory is
           wired if its name or any file in it is referenced.
  ALLOWLIST scripts/wiring_allowlist.txt: one Lean module name or scripts/ path per line,
           `# reason` mandatory by convention.  An entry that matches nothing orphaned is
           itself an error, so the list cannot go stale.

Exit 0 clean, 1 orphans found, 2 the tree has no Autoform/ directory (nothing checked).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

LEAN_ROOTS = {"Autoform", "Autoform.CI", "Autoform.Runtime"}
IGNORED_LEAN_DIRS = ("Autoform/Generated", "Autoform/SpecsGen")
ALLOWLIST = "scripts/wiring_allowlist.txt"
REF_DIRS = ("src", "scripts", "cartographer", ".github", "tests")
REF_FILES = ("autoform.sh", "assure.sh", "action.yml")
SKIP_PARTS = {".lake", "__pycache__", ".git", ".pytest_cache"}


def _files(base: Path):
    if base.is_file():
        yield base
        return
    if not base.is_dir():
        return
    for p in sorted(base.rglob("*")):
        if p.is_file() and not (SKIP_PARTS & set(p.relative_to(base).parts)):
            yield p


def _text(p: Path) -> str:
    try:
        return p.read_text(errors="replace")
    except OSError:
        return ""


def strip_lean_comments(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


IMPORT_RE = re.compile(r"^[ \t]*(?:public[ \t]+|meta[ \t]+)*import[ \t]+([^\n]+)", re.M)


def imports_of(path: Path) -> set[str]:
    found: set[str] = set()
    for m in IMPORT_RE.finditer(strip_lean_comments(_text(path))):
        found.update(t for t in m.group(1).split() if re.fullmatch(r"[\w.«»']+", t))
    return found


def lean_modules(root: Path) -> dict[str, Path]:
    mods = {}
    base = root / "Autoform"
    for p in _files(base):
        if p.suffix != ".lean":
            continue
        rel = p.relative_to(root).as_posix()
        if any(rel.startswith(d + "/") for d in IGNORED_LEAN_DIRS):
            continue
        mods[rel[:-5].replace("/", ".")] = p
    return mods


def lean_orphans(root: Path) -> list[str]:
    mods = lean_modules(root)
    imported: set[str] = set()
    for p in _files(root):
        if p.suffix == ".lean" or p.name.endswith(".lean.tmpl"):
            if SKIP_PARTS & set(p.relative_to(root).parts):
                continue
            own = p.relative_to(root).as_posix()[:-5].replace("/", ".")
            imported |= imports_of(p) - {own}
    return sorted(m for m in mods if m not in imported and m not in LEAN_ROOTS)


def script_orphans(root: Path) -> list[str]:
    sdir = root / "scripts"
    if not sdir.is_dir():
        return []
    corpus: list[tuple[Path, str]] = []
    for d in REF_DIRS:
        corpus += [
            (p, _text(p)) for p in _files(root / d) if p.relative_to(root).as_posix() != ALLOWLIST
        ]
    corpus += [(root / f, _text(root / f)) for f in REF_FILES if (root / f).is_file()]
    tools = root / "docs" / "tools.md"
    backticked = set(re.findall(r"`([^`\n]+)`", _text(tools))) if tools.is_file() else set()
    backticked |= {Path(b).name for b in backticked}

    def referenced(name: str, stem: str | None, own: set[Path]) -> bool:
        if name in backticked:
            return True
        pat = re.compile(r"(?<![\w.-])" + re.escape(name) + r"(?![\w-])")
        imp = (
            re.compile(
                r"(?:\bimport\s+(?:[\w.]*\.)?%s\b|\bfrom\s+(?:[\w.]*\.)?%s\s+import\b"
                r"|\bscripts\.%s\b)" % ((re.escape(stem),) * 3)
            )
            if stem
            else None
        )
        for p, t in corpus:
            if p in own:
                continue
            if pat.search(t) or (imp and imp.search(t)):
                return True
        return False

    bad = []
    for entry in sorted(sdir.iterdir()):
        if entry.name in SKIP_PARTS or entry.as_posix().endswith(ALLOWLIST):
            continue
        if entry.is_dir():
            members = [p for p in _files(entry)]
            own = set(members)
            ok = referenced(entry.name, None, own) or any(
                referenced(p.name, p.stem if p.suffix == ".py" else None, own) for p in members
            )
        else:
            ok = referenced(entry.name, entry.stem if entry.suffix == ".py" else None, {entry})
        if not ok:
            bad.append(entry.relative_to(root).as_posix())
    return bad


def read_allowlist(root: Path) -> list[str]:
    p = root / ALLOWLIST
    if not p.is_file():
        return []
    return [
        ln.split("#", 1)[0].strip()
        for ln in p.read_text().splitlines()
        if ln.split("#", 1)[0].strip()
    ]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    root = Path(ap.parse_args(argv).root)
    if not (root / "Autoform").is_dir():
        print(f"check_wiring: no Autoform/ directory under {root}; nothing checked")
        return 2
    allow = set(read_allowlist(root))
    lean, scripts = lean_orphans(root), script_orphans(root)
    stale = sorted(allow - set(lean) - set(scripts))
    lean = [m for m in lean if m not in allow]
    scripts = [s for s in scripts if s not in allow]
    for title, items in (
        ("Lean modules imported by nothing", lean),
        ("scripts/ entries neither referenced nor listed in docs/tools.md", scripts),
        (f"stale {ALLOWLIST} entries (not orphans any more)", stale),
    ):
        if items:
            print(f"{title}:")
            for i in items:
                print(f"  {i}")
    if lean or scripts or stale:
        print(f"check_wiring: FAIL ({len(lean)} Lean, {len(scripts)} scripts, {len(stale)} stale)")
        return 1
    print("check_wiring: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
