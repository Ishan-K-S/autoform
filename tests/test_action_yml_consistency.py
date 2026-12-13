"""action.yml and .github/workflows/*.yml agree with the repository and the CLI.

Checked, all statically (nothing is run, no Lean, Joern or network):

* every repo path a `run:` script names exists (`scripts/...`, `tests/...`,
  `$GITHUB_ACTION_PATH/lean-toolchain`, `-r requirements.txt`, ...);
* every `autoform <subcommand> --flag` (and `args=(pr ...)` / `args+=(--flag ...)` array
  built for it) names a subcommand and flags the real `cli.build_parser()` accepts;
* every input action.yml declares is used, every `inputs.X` it reads is declared, every
  `with:` key a workflow passes to this action is declared, and every `steps.<id>.outputs.<n>`
  the action exposes is written by that step;
* every third-party `uses:` is pinned to a full commit SHA, the stated policy
  (docs/packaging.md "Every third-party action in every workflow is pinned to a full
  commit SHA"; docs/adoption.md "Release supply chain").

Each checker takes parsed data, so the synthetic tests below feed it deliberately broken
input and assert it complains; the real-file tests assert it does not.
Needs PyYAML (skipped when absent; it is not in the `test` extra).
"""

from __future__ import annotations

from pathlib import Path
import argparse
import re
import shlex
import subprocess
import sys

import pytest

yaml = pytest.importorskip("yaml")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from autoform import cli  # noqa: E402

ACTION = ROOT / "action.yml"
WORKFLOWS = sorted((ROOT / ".github" / "workflows").glob("*.yml"))

SHA = re.compile(r"@[0-9a-f]{40}$")
REPO_DIRS = r"(?:scripts|tests|examples|cartographer|docs|src|Autoform)"
ROOT_FILES = (
    r"(?:requirements(?:-machine)?\.txt|lean-toolchain|joern-version|joern-sha512|"
    r"lakefile\.toml|lake-manifest\.json|build_support\.py|pyproject\.toml)"
)
# `$GITHUB_ACTION_PATH/x` is the action's own checkout, i.e. the repo root.
PATH_RE = re.compile(
    rf"(?<![\w/.$}}-])(?:\$GITHUB_ACTION_PATH/|\"\$GITHUB_ACTION_PATH/)?"
    rf"({REPO_DIRS}/[\w./@*-]+|{ROOT_FILES})(?![\w/*-])"
)
ACTION_PATH_RE = re.compile(r"\$GITHUB_ACTION_PATH/([\w./-]+)")


def load(path):
    return yaml.safe_load(Path(path).read_text())


def walk(node):
    """Every mapping and list element in a parsed document."""
    yield node
    if isinstance(node, dict):
        for value in node.values():
            yield from walk(value)
    elif isinstance(node, list):
        for value in node:
            yield from walk(value)


def run_scripts(doc):
    """(step name, script) for every `run:` in a workflow or composite action."""
    return [
        (str(node.get("name") or node["run"].strip().splitlines()[0]), node["run"])
        for node in walk(doc)
        if isinstance(node, dict) and isinstance(node.get("run"), str)
    ]


def logical_lines(script):
    """Shell lines with continuations joined and comment-only lines dropped."""
    joined = re.sub(r"\\\n\s*", " ", script)
    return [
        line.strip()
        for line in joined.splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]


# --- repo paths -------------------------------------------------------------------


def gitignored(root, rel):
    """A build product the workflow generates itself (e.g. Autoform/Generated/V8Base.lean)."""
    try:
        return (
            subprocess.run(
                ["git", "check-ignore", "-q", rel], cwd=root, capture_output=True
            ).returncode
            == 0
        )
    except OSError:
        return False


def script_path_problems(script, root):
    found = set()
    for line in logical_lines(script):
        line = re.sub(r"\s#.*$", "", line)
        found.update(m.group(1) for m in PATH_RE.finditer(line))
        found.update(m.group(1) for m in ACTION_PATH_RE.finditer(line))
    problems = []
    for rel in sorted(found):
        rel = rel.rstrip(".,;:)")
        if "$" in rel or "@MODULE@" in rel:
            continue
        if "*" in rel:  # a glob must match something
            if not list(Path(root).glob(rel)) and not gitignored(root, rel):
                problems.append(f"glob matches nothing: {rel}")
        elif not (Path(root) / rel).exists() and not gitignored(root, rel):
            problems.append(f"missing repo path: {rel}")
    return problems


# --- CLI --------------------------------------------------------------------------


def parser_surface(parser):
    """(global option strings, {subcommand: option strings})."""
    glob = set(parser._option_string_actions)
    subs = {}
    for action in parser._actions:
        if getattr(action, "choices", None) and isinstance(action.choices, dict):
            # A subcommand whose only argument is REMAINDER (`machine`) forwards its
            # flags to another frontend, so any flag is accepted: None means "unchecked".
            subs = {
                name: None
                if any(a.nargs == argparse.REMAINDER for a in p._actions)
                else set(p._option_string_actions)
                for name, p in action.choices.items()
            }
    return glob, subs


def _tokens(text):
    try:
        return shlex.split(text, comments=True)
    except ValueError:
        return text.split()


def _check_flags(tokens, sub, glob, subs, where, problems):
    if sub and subs.get(sub, set()) is None:
        return
    allowed = glob | (subs.get(sub) or set() if sub else set())
    for tok in tokens:
        if tok.startswith("--") and len(tok) > 2:
            flag = tok.split("=", 1)[0]
            if flag not in allowed:
                problems.append(
                    f"{where}: `autoform {sub or ''}` has no flag {flag}".replace("  ", " ")
                )


def cli_problems(script, parser):
    glob, subs = parser_surface(parser)
    problems = []
    array_sub = None
    for line in logical_lines(script):
        m = re.match(r"args=\(\s*(\S+)", line)
        if m and m.group(1) in subs:
            array_sub = m.group(1)
            _check_flags(
                _tokens(line[line.index("(") + 1 :].rsplit(")", 1)[0]),
                array_sub,
                glob,
                subs,
                "args array",
                problems,
            )
            continue
        for m in re.finditer(r"args\+=\((.*?)\)", line):
            _check_flags(_tokens(m.group(1)), array_sub, glob, subs, "args+=", problems)
        m = re.match(r"(?:\w+=\S+\s+)*autoform\s+(.*)$", line)
        if not m:
            continue
        tokens = _tokens(m.group(1))
        sub = None
        i = 0
        while i < len(tokens):
            tok = tokens[i]
            if tok in subs:
                sub = tok
                break
            if tok.startswith("-"):
                # global flags: --workspace takes a value, --version does not
                action = parser._option_string_actions.get(tok.split("=", 1)[0])
                i += 1 if (action is None or "=" in tok or action.nargs == 0) else 2
                continue
            if not tok.startswith("$"):  # "${args[@]}" is the array built above
                problems.append(f"unknown autoform subcommand: {tok}")
            break
        if sub is None and "${args[@]}" in line:
            sub = array_sub
        _check_flags(tokens, sub, glob, subs, f"line `{line[:50]}`", problems)
    return problems


# --- inputs / outputs -------------------------------------------------------------


def input_problems(action, with_keys=()):
    declared = set(action.get("inputs") or {})
    steps = (action.get("runs") or {}).get("steps") or []
    body = yaml.safe_dump({"steps": steps, "outputs": action.get("outputs")})
    used = set(re.findall(r"\binputs\.([\w-]+)", body))
    problems = [f"input declared but never used: {n}" for n in sorted(declared - used)]
    problems += [f"input used but not declared: {n}" for n in sorted(used - declared)]
    problems += [
        f"workflow passes undeclared input: {n}" for n in sorted(set(with_keys) - declared)
    ]
    problems += output_problems(action)
    return problems


def output_problems(action):
    problems = []
    steps = {s.get("id"): s for s in (action.get("runs") or {}).get("steps") or [] if s.get("id")}
    for name, out in (action.get("outputs") or {}).items():
        for sid, key in re.findall(
            r"steps\.([\w-]+)\.outputs\.([\w-]+)", str(out.get("value", ""))
        ):
            step = steps.get(sid)
            if step is None:
                problems.append(f"output {name}: no step with id {sid}")
            elif not re.search(
                rf"^\s*echo\s+\"{re.escape(key)}=.*>>\s*\"?\$GITHUB_OUTPUT",
                str(step.get("run", "")),
                re.M,
            ):
                problems.append(f"output {name}: step {sid} never writes {key} to GITHUB_OUTPUT")
    return problems


def action_users(workflow):
    """`with:` key sets of steps that use this repository's own action."""
    return [
        set((n.get("with") or {}))
        for n in walk(workflow)
        if isinstance(n, dict)
        and isinstance(n.get("uses"), str)
        and re.match(r"(?:mbhatt1/autoform@|\./?$)", n["uses"])
    ]


# --- pinning ----------------------------------------------------------------------


def unpinned(doc):
    return sorted(
        n["uses"]
        for n in walk(doc)
        if isinstance(n, dict)
        and isinstance(n.get("uses"), str)
        and not n["uses"].startswith(("./", "docker://"))
        and not SHA.search(n["uses"])
    )


def pin_problems(doc, name):
    return [f"{name}: not pinned to a full commit SHA: {u}" for u in unpinned(doc)]


# --- synthetic broken cases -------------------------------------------------------


def test_missing_script_is_reported(tmp_path):
    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts" / "ok.py").write_text("")
    assert script_path_problems("python3 scripts/ok.py\n", tmp_path) == []
    assert script_path_problems("python3 scripts/nope.py\n", tmp_path) == [
        "missing repo path: scripts/nope.py"
    ]
    (tmp_path / "scripts" / "a.lean").write_text("")
    assert script_path_problems("cat scripts/*.lean\n", tmp_path) == []
    assert script_path_problems("cat scripts/*.nope\n", tmp_path) == [
        "glob matches nothing: scripts/*.nope"
    ]
    assert script_path_problems('cat "$GITHUB_ACTION_PATH/lean-toolchain"\n', tmp_path)
    assert script_path_problems("pip install -r requirements.txt\n", tmp_path)


def test_unknown_flag_and_subcommand_are_reported():
    parser = cli.build_parser()
    assert cli_problems("autoform --workspace w pr . M --base X --sarif s\n", parser) == []
    assert cli_problems("autoform pr . --nope 1\n", parser)
    assert cli_problems("autoform --nope pr .\n", parser)
    assert cli_problems("autoform frobnicate\n", parser)
    assert cli_problems("autoform doctor --base X\n", parser)  # a pr flag on doctor
    assert cli_problems('args=(pr . --base X)\nargs+=(--bogus)\nautoform "${args[@]}"\n', parser)
    assert (
        cli_problems('args=(pr . --base X)\nargs+=(--fail-on y)\nautoform "${args[@]}"\n', parser)
        == []
    )


def test_input_mismatch_is_reported():
    def action(steps, outputs=None):
        return {"inputs": {"a": {}, "b": {}}, "outputs": outputs, "runs": {"steps": steps}}

    ok = action([{"env": {"A": "${{ inputs.a }}", "B": "${{ inputs.b }}"}}])
    assert input_problems(ok) == []
    assert input_problems(action([{"env": {"A": "${{ inputs.a }}"}}])) == [
        "input declared but never used: b"
    ]
    assert input_problems(
        action([{"env": {"A": "${{ inputs.a }} ${{ inputs.b }} ${{ inputs.c }}"}}])
    ) == ["input used but not declared: c"]
    assert input_problems(ok, with_keys={"zzz"}) == ["workflow passes undeclared input: zzz"]


def test_output_not_written_is_reported():
    base = {
        "inputs": {},
        "runs": {"steps": [{"id": "run", "run": 'echo "sarif=x" >> "$GITHUB_OUTPUT"'}]},
    }
    good = dict(base, outputs={"s": {"value": "${{ steps.run.outputs.sarif }}"}})
    assert output_problems(good) == []
    bad = dict(base, outputs={"s": {"value": "${{ steps.run.outputs.nope }}"}})
    assert output_problems(bad)
    assert output_problems(dict(base, outputs={"s": {"value": "${{ steps.zzz.outputs.sarif }}"}}))


def test_unpinned_action_is_reported():
    sha = "a" * 40
    ok = {"steps": [{"uses": f"actions/checkout@{sha}"}, {"uses": "./.github/workflows/ci.yml"}]}
    assert pin_problems(ok, "w") == []
    assert pin_problems({"steps": [{"uses": "actions/checkout@v4"}]}, "w")
    assert pin_problems({"jobs": {"j": {"uses": "o/r/.github/workflows/x.yml@main"}}}, "w")
    assert pin_problems({"steps": [{"uses": f"actions/checkout@{sha[:39]}"}]}, "w")


# --- the real files ---------------------------------------------------------------

REAL = [ACTION] + WORKFLOWS


@pytest.mark.parametrize("path", REAL, ids=lambda p: p.name)
def test_real_repo_paths_exist(path):
    problems = []
    for step, script in run_scripts(load(path)):
        problems += [f"{step}: {p}" for p in script_path_problems(script, ROOT)]
    assert problems == []


@pytest.mark.parametrize("path", REAL, ids=lambda p: p.name)
def test_real_cli_usage_is_valid(path):
    parser = cli.build_parser()
    problems = []
    for step, script in run_scripts(load(path)):
        problems += [f"{step}: {p}" for p in cli_problems(script, parser)]
    assert problems == []


def test_real_action_inputs_and_outputs_consistent():
    with_keys = set()
    for path in WORKFLOWS:
        for keys in action_users(load(path)):
            with_keys |= keys
    assert input_problems(load(ACTION), with_keys) == []


def test_action_users_found():
    # Guards the check above from passing vacuously: the demo workflow uses the action.
    assert any(action_users(load(p)) for p in WORKFLOWS)


@pytest.mark.parametrize("path", REAL, ids=lambda p: p.name)
def test_real_actions_pinned_to_full_sha(path):
    assert pin_problems(load(path), path.name) == []
