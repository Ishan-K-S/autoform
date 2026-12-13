#!/usr/bin/env python3
"""check_cli_docs.py -- does docs/cli.md still describe the parsers the CLI really has?

`autoform` owns one parser (src/autoform/cli.py `build_parser`) and forwards three
subcommands to parsers that are built inside their own `main`:

  machine       scripts/formalize_machine.py                 main()
  formalize     src/autoform/harness/cli.py                  main(), plus `prove`, `diff`, `bench`
  autoformalize src/autoform/nl/pipeline.py                  main()

Those parsers are captured by running each `main` with `ArgumentParser.parse_args`
replaced by a recorder, so nothing is executed and the flag list is the real one.

Checks (every failure names the file and the flag):
  1. every subcommand is a backticked word in docs/cli.md, and every command in its
     "Subcommands" table exists;
  2. every long flag of a command appears in a usage block (a fenced line starting
     `autoform <command>`, with its indented continuation lines) for that command;
  3. a usage block names no flag its command does not define;
  4. every `--flag` anywhere in docs/cli.md is defined by some parser, or is listed in
     EXTERNAL below with the reason it belongs to another tool.

Usage:  scripts/check_cli_docs.py [--doc docs/cli.md]
Exit:   0 consistent; 1 drift; 2 the parsers could not be loaded.
"""

from __future__ import annotations

import argparse
import contextlib
import importlib
import importlib.util
import io
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Flags docs/cli.md mentions that no autoform parser defines, with the reason.
EXTERNAL = {
    "--strict": "scripts/audit_all.py and `autoform doctor` use it; audit_all is not a CLI parser here",
    "--fresh": "`leanchecker --fresh`, an external tool",
    "--conformance-only": "scripts/synth_specs.py flag",
    "--no-cache": "scripts/differential.py flag",
    "--cache-dir": "scripts/differential.py flag",
    "--tests": "scripts/differential.py flag (`autoform pr --tests` is a parser flag too)",
    "--delombok-mode": "Joern java frontend flag",
    "--cov": "pytest-cov option quoted as an example of a project addopt",
    "--literal-inputs": "scripts/differential.py flag",
    "--fuzz-cases": "`python -m autoform.nl.model` flag, documented as absent from autoformalize",
    "--fuzz-seed": "`python -m autoform.nl.model` flag, documented as absent from autoformalize",
    "--fuzz-timeout": "`python -m autoform.nl.model` flag, documented as absent from autoformalize",
    "--help": "argparse built-in",
}


class Flags(set):
    """The long options of one command; `groups` keeps aliases of one option together."""

    def __init__(self):
        super().__init__()
        self.groups = []


class _Captured(Exception):
    def __init__(self, parser):
        self.parser = parser


def _long(action):
    return [o for o in action.option_strings if o.startswith("--") and o != "--help"]


def commands_from_parser(parser, name="", out=None):
    """{command name: Flags} for `parser` and every subparser below it."""
    out = {} if out is None else out
    flags = out.setdefault(name, Flags())
    for action in parser._actions:
        opts = _long(action)
        if opts:
            flags.update(opts)
            flags.groups.append(opts)
        if isinstance(action, argparse._SubParsersAction):
            for sub_name, sub in action.choices.items():
                commands_from_parser(sub, f"{name} {sub_name}".strip(), out)
    return out


def capture(main, argv):
    """The parser `main(argv)` builds and is about to apply, without running anything."""
    saved = (argparse.ArgumentParser.parse_args, argparse.ArgumentParser.parse_known_args)

    def stop(self, *a, **k):
        raise _Captured(self)

    argparse.ArgumentParser.parse_args = stop
    argparse.ArgumentParser.parse_known_args = stop
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            main(argv)
    except _Captured as hit:
        return hit.parser
    finally:
        argparse.ArgumentParser.parse_args, argparse.ArgumentParser.parse_known_args = saved
    raise RuntimeError(f"{main.__module__}.main({argv}) never reached parse_args")


def real_commands():
    sys.path.insert(0, str(ROOT / "src"))
    sys.path.insert(0, str(ROOT))
    sys.path.insert(0, str(ROOT / "scripts"))
    from autoform import cli
    from autoform.harness import bench, cli as harness
    from autoform.nl import pipeline

    spec = importlib.util.spec_from_file_location(
        "formalize_machine", ROOT / "scripts/formalize_machine.py"
    )
    machine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(machine)

    cmds = commands_from_parser(cli.build_parser())
    for name in ("machine", "formalize", "autoformalize"):
        cmds.pop(name, None)
    for name, main, argv in (
        ("machine", machine.main, []),
        ("formalize", harness.main, []),
        ("formalize prove", harness.main, ["prove"]),
        ("formalize diff", harness.main, ["diff"]),
        ("autoformalize", pipeline.main, []),
    ):
        cmds[name] = commands_from_parser(capture(main, argv))[""]
    cmds.update(
        {
            f"formalize bench {k}".strip(): v
            for k, v in commands_from_parser(capture(bench.main, [])).items()
            if k
        }
    )
    return cmds


FENCE = re.compile(r"^\s*```")
FLAG = re.compile(r"(?<![\w-])--[a-z][a-z0-9]*(?:-[a-z0-9]+)*")


def usage_blocks(text, names):
    """{command: [usage text, ...]} from fenced lines starting `<prog> <command>`."""
    ordered = sorted((n for n in names if n), key=lambda n: -len(n.split()))
    found = {}
    fenced = False
    current = None
    for line in text.splitlines():
        if FENCE.match(line):
            fenced, current = not fenced, None
            continue
        if not fenced:
            continue
        if current is not None and line[:1].isspace() and line.strip():
            found[current[0]][current[1]] += " " + line.strip()
            continue
        current = None
        words = line.split()
        if len(words) < 2 or words[0] != USAGE_PROG[0]:
            continue
        rest = " ".join(words[1:])
        for name in ordered:
            if rest == name or rest.startswith(name + " "):
                found.setdefault(name, []).append(line.strip())
                current = (name, len(found[name]) - 1)
                break
    return found


USAGE_PROG = ["autoform"]


def check(cmds, text, prog="autoform", external=EXTERNAL, doc="docs/cli.md"):
    USAGE_PROG[0] = prog
    errors = []
    union = set()
    for flags in cmds.values():
        union |= flags
    names = [n for n in cmds if n]

    blocks = usage_blocks(text, names)
    for name in names:
        if (
            name not in blocks
            and f"`{name}`" not in text
            and not re.search(rf"`{re.escape(name)}[ `]", text)
        ):
            errors.append(f"{doc}: subcommand `{name}` is not documented")
    table = re.search(r"^## Subcommands\n(.*?)(?=^#|\Z)", text, re.S | re.M)
    if table:
        for row in re.findall(r"^\|\s*`([^`]+)`", table.group(1), re.M):
            words = row.split()
            known = [n for n in names if row == n or row.startswith(n + " ")]
            if not known and words[0] not in {n.split()[0] for n in names}:
                errors.append(
                    f"{doc}: Subcommands table lists `{words[0]}`, which is not a subcommand"
                )

    for group in getattr(cmds.get(""), "groups", None) or []:
        if not any(f in text for f in group):
            errors.append(f"{doc}: top-level flag {'/'.join(group)} is not documented")

    for name in names:
        flags = cmds[name]
        used = set()
        for usage in blocks.get(name, []):
            used.update(FLAG.findall(usage))
        if not blocks.get(name) and flags:
            errors.append(
                f"{doc}: `{name}` has no usage block (a fenced `{prog} {name} ...` line) "
                f"for its flags {sorted(flags)}"
            )
            continue
        for group in getattr(flags, "groups", None) or [[f] for f in sorted(flags)]:
            if not used.intersection(group):
                errors.append(
                    f"{doc}: `{name}` flag {'/'.join(group)} is missing from its usage block"
                )
        for flag in sorted(used - flags - {"--help"}):
            errors.append(
                f"{doc}: usage block of `{name}` names {flag}, but the parser does not define it"
            )

    for flag in sorted(set(FLAG.findall(text))):
        if flag not in union and flag not in external:
            errors.append(
                f"{doc}: {flag} is named, but no parser defines it (add it to EXTERNAL with a reason "
                f"if another tool owns it)"
            )
    return errors


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--doc", type=Path, default=ROOT / "docs/cli.md")
    args = ap.parse_args(argv)
    try:
        cmds = real_commands()
    except Exception as exc:  # the parsers themselves failed to load: not drift
        print(
            f"check_cli_docs: cannot load the parsers: {type(exc).__name__}: {exc}", file=sys.stderr
        )
        return 2
    errors = check(
        cmds,
        args.doc.read_text(),
        doc=str(args.doc.relative_to(ROOT)) if args.doc.is_relative_to(ROOT) else str(args.doc),
    )
    for e in errors:
        print(e)
    if errors:
        print(f"check_cli_docs: {len(errors)} drift problem(s)", file=sys.stderr)
        return 1
    print(
        f"check_cli_docs: {len(cmds) - 1} commands, {sum(len(f) for f in cmds.values())} flags, docs consistent"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
