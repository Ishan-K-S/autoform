#!/usr/bin/env python3
"""Behaviour-preserving cleanup of the Python, shell, YAML and TOML sources.

    python scripts/tidy.py                 report what would change, exit 1 if anything would
    python scripts/tidy.py --apply         apply the hygiene fixes
    python scripts/tidy.py --apply --format   also run `ruff format` on FORMAT_PATHS

Every rewrite of a Python file is kept only if the parsed syntax tree of the new text
equals the parsed syntax tree of the old text, so a change can never alter what the
program does (a trailing space inside a triple-quoted string changes the tree and is
therefore left alone). A file that fails to parse is reported and never touched.

Never touched at all: Lean sources (kernel-checked, and `#guard_msgs` output is
whitespace-sensitive), JSON, generated modules, artifacts, test fixtures, examples and
licence files, because tests, provenance records or hashes bind their exact bytes.
Only .py files lose trailing whitespace; Markdown, shell, YAML and TOML only get a single
final newline, because trailing whitespace can be content there.

`--format` is limited to FORMAT_PATHS, and never touches a file a provenance record names, because
scripts/check_provenance.py re-checks those files' digests.
"""

from __future__ import annotations

import argparse
import ast
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

HYGIENE_SUFFIXES = {".py"}
# Trailing whitespace can be content in these (a YAML block scalar, a shell here-document, a
# Markdown hard line break), so they only get their end-of-file newline normalised.
EOF_ONLY_SUFFIXES = {".md", ".sh", ".yml", ".yaml", ".toml", ".in", ".cfg", ".ini"}
EXCLUDED_PARTS = {
    "Autoform",
    "artifacts",
    "provenance",
    "licenses",
    "examples",
    "fixtures",
    "node_modules",
    ".git",
    ".lake",
    ".autoform-work",
    "__pycache__",
    ".venv",
    "build",
    "dist",
}
FORMAT_PATHS = ("src", "tests", "scripts", "cartographer")
LINE_LENGTH = 100


def tracked_files(root: Path) -> list[Path]:
    out = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z"], capture_output=True, check=True
    )
    return [root / p for p in out.stdout.decode().split("\0") if p]


def digest_bound(root: Path) -> set[str]:
    """Repo paths named in a provenance record. Their digests are recorded and re-checked by
    scripts/check_provenance.py, so reformatting one would invalidate the record."""
    bound: set[str] = set()
    pattern = re.compile(r'"((?:scripts|cartographer|src|Autoform)/[A-Za-z0-9_./-]+)"')
    for rec in (root / "provenance").glob("**/*.json") if (root / "provenance").is_dir() else ():
        try:
            bound.update(pattern.findall(rec.read_text(encoding="utf-8")))
        except (OSError, UnicodeDecodeError):
            continue
    return bound


def in_scope(path: Path, root: Path) -> bool:
    rel = path.relative_to(root)
    return not (EXCLUDED_PARTS & set(rel.parts))


def strip_trailing_whitespace(text: str) -> str:
    # Split on "\n" only so a CRLF file keeps its "\r" until it is stripped as whitespace;
    # line endings are normalised to "\n" and the file ends with exactly one newline.
    lines = [line.rstrip(" \t\r") for line in text.split("\n")]
    while lines and lines[-1] == "":
        lines.pop()
    return "\n".join(lines) + "\n" if lines else ""


def ensure_single_final_newline(text: str) -> str:
    if not text:
        return text
    return text.rstrip("\n") + "\n"


def same_syntax_tree(before: str, after: str) -> bool:
    try:
        return ast.dump(ast.parse(before)) == ast.dump(ast.parse(after))
    except SyntaxError:
        return False


def ruff_format(text: str, name: str) -> str | None:
    try:
        run = subprocess.run(
            [
                sys.executable,
                "-m",
                "ruff",
                "format",
                "--line-length",
                str(LINE_LENGTH),
                "--stdin-filename",
                name,
                "-",
            ],
            input=text,
            capture_output=True,
            text=True,
            timeout=120,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    return run.stdout if run.returncode == 0 else None


def tidy_text(
    path: Path, text: str, fmt: bool, format_roots: tuple[Path, ...]
) -> tuple[str, str | None]:
    """Return (new text, reason it was left alone or None)."""
    suffix = path.suffix
    if suffix in EOF_ONLY_SUFFIXES:
        return ensure_single_final_newline(text), None
    if suffix not in HYGIENE_SUFFIXES:
        return text, None
    new = strip_trailing_whitespace(text)
    if suffix == ".py":
        if not same_syntax_tree(text, new):
            new = text if not _parses(text) else _hygiene_keeping_strings(text)
            if new == text and not _parses(text):
                return text, "does not parse; left alone"
        if fmt and any(root in path.parents for root in format_roots):
            formatted = ruff_format(new, path.name)
            if formatted is not None and same_syntax_tree(new, formatted):
                new = formatted
    return new, None


def _parses(text: str) -> bool:
    try:
        ast.parse(text)
        return True
    except SyntaxError:
        return False


def _hygiene_keeping_strings(text: str) -> str:
    """Strip trailing whitespace line by line, keeping each stripped line only when the
    tree is unchanged; a line inside a multi-line string literal therefore stays as is."""
    lines = text.split("\n")
    for i, line in enumerate(lines):
        stripped = line.rstrip(" \t\r")
        if stripped == line:
            continue
        trial = lines[:i] + [stripped] + lines[i + 1 :]
        if same_syntax_tree(text, "\n".join(trial)):
            lines[i] = stripped
    out = "\n".join(lines)
    candidate = ensure_single_final_newline(out)
    return candidate if same_syntax_tree(text, candidate) else out


def run(
    root: Path, apply: bool, fmt: bool, only: list[str] | None = None
) -> tuple[list[Path], list[str]]:
    changed: list[Path] = []
    notes: list[str] = []
    format_roots = tuple(root / p for p in FORMAT_PATHS)
    bound = digest_bound(root)
    for path in tracked_files(root):
        if not path.is_file() or not in_scope(path, root):
            continue
        if only and not any(str(path.relative_to(root)).startswith(o) for o in only):
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        rel = str(path.relative_to(root))
        if rel in bound:
            continue
        new, why = tidy_text(path, text, fmt, format_roots)
        if why:
            notes.append(f"{path.relative_to(root)}: {why}")
        if new != text:
            changed.append(path)
            if apply:
                path.write_text(new, encoding="utf-8")
    return changed, notes


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--apply", action="store_true", help="write the changes (default: report only)")
    ap.add_argument(
        "--format", action="store_true", help="also run ruff format on " + ", ".join(FORMAT_PATHS)
    )
    ap.add_argument(
        "--root", type=Path, default=ROOT, help="repository root (default: this checkout)"
    )
    ap.add_argument("paths", nargs="*", help="limit to files under these repo-relative prefixes")
    args = ap.parse_args(argv)
    changed, notes = run(args.root.resolve(), args.apply, args.format, args.paths or None)
    for n in notes:
        print("note:", n)
    verb = "rewrote" if args.apply else "would rewrite"
    for path in changed:
        print(f"{verb}: {path.relative_to(args.root.resolve())}")
    print(f"tidy: {len(changed)} file(s) {'rewritten' if args.apply else 'need tidying'}")
    return 0 if args.apply or not changed else 1


if __name__ == "__main__":
    sys.exit(main())
