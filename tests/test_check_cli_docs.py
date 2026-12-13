"""scripts/check_cli_docs.py on synthetic parsers and docs (no Lean, Joern or workspace)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_cli_docs as c  # noqa: E402


def parser():
    p = argparse.ArgumentParser(prog="tool")
    p.add_argument("--workspace")
    sub = p.add_subparsers(dest="command")
    a = sub.add_parser("alpha")
    a.add_argument("--one")
    a.add_argument("--two", "--deux", action="store_true")
    sub.add_parser("beta").add_argument("--three")
    return p


def commands():
    return c.commands_from_parser(parser())


DOC_OK = """\
## Subcommands

| command | what |
|---|---|
| `alpha SRC` | a |
| `beta` | b |

```
tool alpha SRC [--one X] [--two]
tool beta [--three N]
```
Global `--workspace DIR`, alias --deux.

## Next
"""


def test_commands_from_parser_walks_subcommands_and_aliases():
    cmds = commands()
    assert set(cmds) == {"", "alpha", "beta"}
    assert cmds["alpha"] == {"--one", "--two", "--deux"}
    assert cmds[""] == {"--workspace"}


def test_help_flags_are_ignored():
    p = argparse.ArgumentParser()
    p.add_argument("--x")
    assert c.commands_from_parser(p)[""] == {"--x"}


def test_consistent_docs_pass():
    assert c.check(commands(), DOC_OK, prog="tool") == []


def test_undocumented_flag_is_reported():
    doc = DOC_OK.replace("[--one X] ", "")
    errs = c.check(commands(), doc, prog="tool")
    assert any("alpha" in e and "--one" in e for e in errs)


def test_flag_documented_only_for_another_command_is_reported():
    doc = DOC_OK.replace("[--three N]", "[--three N] [--one X]")
    doc = doc.replace("[--one X] [--two]", "[--two]")
    errs = c.check(commands(), doc, prog="tool")
    assert any("alpha" in e and "--one" in e and "missing" in e for e in errs)
    assert any("beta" in e and "--one" in e and "does not define" in e for e in errs)


def test_unknown_flag_in_prose_is_reported():
    errs = c.check(commands(), DOC_OK + "\nUse --ghost for fun.\n", prog="tool")
    assert any("--ghost" in e for e in errs)


def test_external_allowlist_silences_prose_flag():
    doc = DOC_OK + "\nUse --ghost for fun.\n"
    assert c.check(commands(), doc, prog="tool", external={"--ghost": "other tool"}) == []


def test_undocumented_subcommand_and_table_phantom():
    doc = DOC_OK.replace("| `beta` | b |\n", "| `gamma` | g |\n").replace(
        "tool beta [--three N]\n", ""
    )
    errs = c.check(commands(), doc, prog="tool")
    assert any("beta" in e and "subcommand" in e for e in errs)
    assert any("gamma" in e for e in errs)


def test_usage_block_continuation_lines_count():
    doc = DOC_OK.replace(
        "tool alpha SRC [--one X] [--two]", "tool alpha SRC [--one X]\n           [--two]"
    )
    assert c.check(commands(), doc, prog="tool") == []


def test_nested_command_longest_prefix():
    cmds = dict(commands())
    cmds["alpha sub"] = c.Flags()
    cmds["alpha sub"].update({"--deep"})
    doc = DOC_OK + "\n```\ntool alpha sub [--deep]\n```\n"
    assert c.check(cmds, doc, prog="tool") == []
    errs = c.check(cmds, DOC_OK, prog="tool")
    assert any("alpha sub" in e and "--deep" in e for e in errs)


def test_real_tree_is_clean():
    assert c.main([]) == 0


def test_missing_top_level_flag_is_reported():
    errs = c.check(commands(), DOC_OK.replace("Global `--workspace DIR`, ", ""), prog="tool")
    assert any("--workspace" in e for e in errs)
