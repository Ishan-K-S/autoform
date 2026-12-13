#!/usr/bin/env python3
"""Source-level mutation gate for Lean definitions (STRATEGY.md §8/§13, Tier 3).

The dependency-vacuity check (`#audit_depends`) is *necessary* but not *sufficient*:
a theorem can mention a definition and still say nothing about it. The sufficient test
is mutation, as in IronSpec (specification validation) and MutantChick (Coq): inject a
bug into the *implementation*, rebuild, and see whether the theorem still proves.

  * mutant makes the proof fail  -> the mutant is KILLED: the theorem has teeth.
  * mutant compiles unchanged    -> the mutant SURVIVED: the theorem is vacuous with
                                    respect to that bug, and must be scored a FAILURE.

Two modes:

  1. **Hand-written Lean** (the original). Theorems and definitions live in one file;
     mutate the definitions, rebuild that file.

         mutate.py Autoform/Lang/Imp/Semantics.lean Autoform.Lang.Imp.Semantics

  2. **Translated modules** (`Autoform/Generated/*.lean`). A generated module is a data
     literal and contains no theorems at all, so the file that is mutated and the file
     that is rebuilt are different, and the interesting operators are perturbations of
     the *embedded* program rather than of Lean tokens (see `gen_mutants_generated`).

         mutate.py Autoform/Generated/Cachetools.lean Autoform.Generated.Cachetools \
                   --spec-file Autoform/Specs/CachetoolsSpec.lean \
                   --spec-module Autoform.Specs.CachetoolsSpec \
                   --decls f_...,f_...

     `--decls` restricts the mutation population to the functions the theorems are about.
     Without it the score measures *coverage* (how much of a 233-function module is
     specified) rather than *vacuity* (whether the specifications that exist have teeth),
     and the two must not be conflated. Report both, separately.

The `module` field written to the JSON report is the module that was MUTATED, because
`scripts/sacm.py` attributes G4 (specification non-vacuity) by that field, and the subject
of the claim is the subject of the mutations.

Usage:
    mutate.py <lean-file> <module-name> [--theorems a,b,c] [--decls d,e,f]
              [--spec-file PATH] [--spec-module MOD] [--generated]
              [--max-mutants N] [--timeout S] [--restore-timeout S]
              [--json PATH] [--seed N]
    mutate.py <lean-file> --recover

Only definitions (`def`/`abbrev`/`instance`) are mutated; theorems are left alone --
mutating the proof would prove nothing about the specification.

Interruption and recovery. Before the first mutant is written, every file of the model
gets a `<file>.mutate-backup` sibling holding its original text; the backup is the
exclusive marker that a run owns the module (a second run refuses to start, and
`scripts/differential.py` reports `mutation_in_progress`). SIGINT, SIGTERM and SIGHUP
are all turned into `KeyboardInterrupt` so that the restore path runs and the marker is
removed on a `kill` or a CI cancel, not only on Ctrl-C. If a run was killed harder than
that (SIGKILL, power loss) the mutant and the marker are still on disk; `--recover`
copies each `.mutate-backup` back over its file, removes the marker, and exits 0 --
or 1 when there is no backup to recover. Either way, rebuild (`lake build <module>`)
before trusting any `.olean` that was produced while the mutant was live.

After the last mutant the original source is rebuilt, bounded by `--restore-timeout`
(default: three times `--timeout`). The report's `status` distinguishes a restore build
that FAILED (`RESTORE_FAILED`: the restored source does not compile, which should be
impossible and means the tree is not what the baseline built) from one that TIMED OUT
(`RESTORE_TIMEOUT`: the source is restored and every verdict stands, but the tree's
build state is unverified until the operator runs `lake build <module>`). Neither lets
the gate exit 0.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import signal
import subprocess
import sys
import time

import generated_module
import vacuity_rank

# ---------------------------------------------------------------------------
# declaration map: which source lines belong to which declaration
# ---------------------------------------------------------------------------

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|partial\s+|noncomputable\s+|unsafe\s+)*"
    r"(theorem|lemma|example|def|abbrev|instance|inductive|structure|class)\b\s*([A-Za-z_][A-Za-z0-9_\'!?.₀-₉]*)?"
)

THEOREM_KINDS = {"theorem", "lemma"}
DEF_KINDS = {"def", "abbrev", "instance"}
# inductives are *specifications*, not implementations: mutating them mutates the
# thing the theorem is stated against, which proves nothing. They are parsed only so
# their lines are not misattributed to the preceding definition.
SPEC_KINDS = {"inductive", "structure", "class"}
COMMAND_RE = re.compile(
    r"^\s*(?:#\w+|(?:import|open|namespace|section|end|variable|universe|"
    r"set_option|attribute|run_cmd|initialize|syntax|macro|elab)\b)"
)


class Decl:
    def __init__(self, kind, name, start):
        self.kind, self.name, self.start, self.end = kind, name, start, start

    def __repr__(self):
        return f"<{self.kind} {self.name} {self.start}-{self.end}>"


def parse_decls(lines):
    """Return declarations with 1-based inclusive line ranges."""
    from audit_all import strip_lean_comments

    decls = []
    for i, line in enumerate(strip_lean_comments("".join(lines)).splitlines(), start=1):
        m = DECL_RE.match(line)
        if m:
            decls.append(Decl(m.group(1), m.group(2) or f"<anon@{i}>", i))
        elif COMMAND_RE.match(line):
            # An audit command or output pin after a theorem is not part of its
            # proof. Its diagnostic cannot establish that the theorem failed.
            decls.append(Decl("command", f"<command@{i}>", i))
    for j, d in enumerate(decls):
        d.end = (decls[j + 1].start - 1) if j + 1 < len(decls) else len(lines)
    return decls


def decl_at(decls, line):
    for d in decls:
        if d.start <= line <= d.end:
            return d
    return None


# ---------------------------------------------------------------------------
# mutation operators
# ---------------------------------------------------------------------------


class Mutant:
    def __init__(self, op, line, old, new, decl):
        self.op, self.line, self.old, self.new, self.decl = op, line, old, new, decl

    @property
    def diff(self):
        return f"{self.decl} L{self.line} [{self.op}]\n  - {self.old.rstrip()}\n  + {self.new.rstrip()}"

    def to_json(self):
        record = {
            "op": self.op,
            "line": self.line,
            "decl": self.decl,
            "before": self.old.rstrip(),
            "after": self.new.rstrip(),
        }
        if getattr(self, "part", None):
            record["part"] = self.part
        return record


def _pair_swaps(pairs):
    """Build a list of (compiled-regex, replacement-fn) for token-level swaps."""
    out = []
    for a, b in pairs:
        out.append((a, b))
        out.append((b, a))
    return out


# tokens are matched with surrounding-space discipline so we do not rewrite
# identifiers or comment prose.
ARITH = _pair_swaps([("+", "-"), ("*", "/")])
CMP = _pair_swaps([("<", ">"), ("≤", "≥"), ("<=", ">="), ("==", "!="), ("≤", "<"), ("≥", ">")])
BOOL_OPS = _pair_swaps([("&&", "||")])
LIT_BOOL = _pair_swaps([("true", "false")])


def _token_mutations(op_name, text, swaps, word=False):
    """Yield (new_text, description) for each single-occurrence token swap."""
    results = []
    for src, dst in swaps:
        if word:
            pat = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(src) + r"(?![A-Za-z0-9_])")
        else:
            pat = re.compile(r"(?<=\s)" + re.escape(src) + r"(?=\s)")
        for m in pat.finditer(text):
            results.append((text[: m.start()] + dst + text[m.end() :], f"{op_name}:{src}->{dst}"))
    return results


INT_LIT = re.compile(r"(?<![A-Za-z0-9_.])(\d+)(?![A-Za-z0-9_.])")
ITE = re.compile(r"\bif\s+(.+?)\s+then\s+(.+?)\s+else\s+(.+)$")
ARM = re.compile(r"^(\s*\|\s*.+?=>)(\s*)(\S.*)$")


def gen_mutants(lines, decls):
    """Generate one-at-a-time mutants of every definition body in the file."""
    mutants = []
    defs = [d for d in decls if d.kind in DEF_KINDS]

    # per-definition "default" RHS used by the match-arm-deletion operator
    default_rhs = {}
    for d in defs:
        for ln in range(d.start, d.end + 1):
            m = ARM.match(lines[ln - 1])
            if m and "=>" not in m.group(3):
                default_rhs.setdefault(d.name, m.group(3).strip())
                break

    for d in defs:
        for ln in range(d.start, d.end + 1):
            raw = lines[ln - 1]
            code = raw.split("--")[0]
            if not code.strip() or code.lstrip().startswith(("/-", "-/", "*")):
                continue

            cand = []
            cand += _token_mutations("arith", raw, ARITH)
            cand += _token_mutations("cmp", raw, CMP)
            cand += _token_mutations("bool", raw, BOOL_OPS)
            cand += _token_mutations("lit", raw, LIT_BOOL, word=True)

            # off-by-one on integer literals
            for m in INT_LIT.finditer(code):
                for delta in (1, -1):
                    v = int(m.group(1)) + delta
                    if v < 0:
                        continue
                    cand.append(
                        (raw[: m.start()] + str(v) + raw[m.end() :], f"offbyone:{m.group(1)}->{v}")
                    )

            # swap the branches of an if-then-else
            m = ITE.search(code)
            if m:
                swapped = (
                    code[: m.start()]
                    + f"if {m.group(1)} then {m.group(3).rstrip()} else {m.group(2)}"
                )
                cand.append((swapped + "\n", "ite-swap"))

            # delete a match arm's body: replace it with the definition's default RHS
            m = ARM.match(raw)
            if (
                m
                and d.name in default_rhs
                and m.group(3).strip() != default_rhs[d.name]
                and "=>" not in m.group(3)
            ):
                cand.append((m.group(1) + m.group(2) + default_rhs[d.name] + "\n", "arm-delete"))

            for new, op in cand:
                if new != raw:
                    mutants.append(Mutant(op, ln, raw, new, d.name))
    return mutants


# ---------------------------------------------------------------------------
# mutation operators for *translated* modules (`Autoform/Generated/*.lean`)
# ---------------------------------------------------------------------------
#
# A generated module is not code in the usual sense: it is a giant data literal,
#
#     def f_x : Func := { name := "...", params := [...], body := (.seq (.assign ...) ...) }
#
# so the operators above (which swap Lean-level `+`/`<`/`&&` tokens) find almost nothing
# to do. The interesting perturbations are perturbations of the *embedded program*: the
# operator string inside `Expr.binop`, the polarity flag of `Expr.inOp`/`Expr.isOp`, the
# choice of field or variable name, whether a statement returns or merely evaluates, and
# whether a branch of a `Stmt.seq` happens at all.
#
# These are exactly the bugs a specification about translated code is supposed to notice,
# and they are the reason G4 could not previously be supported for a translated module:
# the gate had no operator that could touch one.

# `.binop "OP"` — the embedded operator. Swaps stay inside an equivalence class
# (arithmetic for arithmetic, comparison for comparison) so the mutant remains
# type-correct in the object language and the failure is behavioural, not syntactic.
AST_BINOP_SWAPS = {
    "+": "-",
    "-": "+",
    "*": "+",
    "/": "*",
    "%": "/",
    "<": "<=",
    "<=": "<",
    ">": ">=",
    ">=": ">",
    "==": "!=",
    "!=": "==",
    "&&": "||",
    "||": "&&",
}
AST_BINOP = re.compile(r'(\.binop\s+")([^"]+)(")')
AST_UNOP = re.compile(r'(\.unop\s+")([^"]+)(")')

# The generated modules are pretty-printed, so a `.binop` whose arguments are long is
# emitted with the operator string on its OWN line:
#
#     (.binop
#       "||"
#       (.binop "==" (.name "rhs") (.lit (.int 0)))
#       ...)
#
# The single-line patterns above cannot see that operator at all, so before this the
# top-level `||` of V8's `SignedMod32` guard — precisely the operator the documented
# contract is about — generated no mutant, and the gate scored 100% while never having
# attacked it. A blind operator is silence reading as success. `AST_OP_ALONE` matches
# such a continuation line, and it is only applied when the *previous* non-blank line
# ends in `.binop`/`.unop`, so it cannot fire on an ordinary string literal.
AST_OP_ALONE = re.compile(r'^(\s*")([^"]+)(")\s*$')
AST_OP_HEAD = re.compile(r"\.(binop|unop)\s*$")
AST_UNOP_SWAPS = {"-": "+", "!": "-", "~": "-"}


def swapped_operator(operator, swaps):
    """Keep the source family and width when perturbing typed operator tags."""
    if operator.startswith(("num:", "py:", "js:")):
        prefix, separator, suffix = operator.rpartition(":")
        changed = swaps.get(suffix)
        return prefix + separator + changed if changed else None
    return swaps.get(operator)


# `.inOp neg` / `.isOp neg` — the negation flag. Flipping it inverts every membership or
# identity test, which is a silent wrong answer rather than a crash.
AST_POLARITY = re.compile(r"(\.(?:inOp|isOp)\s+)(true|false)\b")

# `.ret e` vs `.expr e`: evaluate-and-return versus evaluate-and-discard. The classic
# "forgot the return statement" bug, and invisible to any specification that only talks
# about the shape of the AST.
AST_RET = re.compile(r"\(\.ret\b")
AST_EXPR = re.compile(r"\(\.expr\b")

# literals inside the embedded program
AST_INT = re.compile(r"\(\.int\s+(-?\d+)\)")
AST_BOOL = re.compile(r"\(\.bool\s+(true|false)\)")

# field access / mutation: `(.field (.name "self") "F")`, `(.setField _ "F" _)`
AST_FIELD = re.compile(r'(\.field\s+\([^()]*\)\s+")([^"]+)(")')
AST_SETFIELD = re.compile(r'(\.setField\s+\([^()]*\)\s+")([^"]+)(")')
AST_NAME = re.compile(r'(\.name\s+")([^"]+)(")')
AST_ASSIGN = re.compile(r'(\.assign\s+")([^"]+)(")')

# a line that is a self-contained, balanced statement term — the unit the `seq`-deletion
# operator can remove without disturbing the surrounding parenthesis structure.
STMT_HEADS = ("(.assign ", "(.setField ", "(.expr ", "(.ret ", "(.raise ", "(.del ", "(.setIndex ")


def _balanced(text):
    depth = 0
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def _decl_strings(lines, d, pat, group=2):
    """Every distinct value of capture `group` of `pat` inside declaration `d`."""
    seen = []
    for ln in range(d.start, d.end + 1):
        for m in pat.finditer(lines[ln - 1]):
            v = m.group(group)
            if v not in seen:
                seen.append(v)
    return seen


def gen_mutants_generated(lines, decls):
    """Mutants of a machine-generated module: perturb the *embedded program*."""
    mutants = []
    defs = [d for d in decls if d.kind in DEF_KINDS]

    for d in defs:
        # alternative names available for the name/field-swap operators, taken from the
        # same declaration so the mutant stays plausible rather than obviously broken.
        params = []
        for ln in range(d.start, d.end + 1):
            m = re.search(r"params := \[(.*?)\]", lines[ln - 1])
            if m:
                params = re.findall(r'"([^"]*)"', m.group(1))
        fields = _decl_strings(lines, d, AST_FIELD) + _decl_strings(lines, d, AST_SETFIELD)
        names = _decl_strings(lines, d, AST_NAME)

        for ln in range(d.start, d.end + 1):
            raw = lines[ln - 1]
            if raw.lstrip().startswith("--") or raw.lstrip().startswith("/-"):
                continue
            cand = []

            def sub_at(m, repl, op):
                cand.append((raw[: m.start()] + repl + raw[m.end() :], op))

            for m in AST_BINOP.finditer(raw):
                nw = swapped_operator(m.group(2), AST_BINOP_SWAPS)
                if nw:
                    sub_at(m, m.group(1) + nw + m.group(3), f"ast-binop:{m.group(2)}->{nw}")
            # operator string on a continuation line of a pretty-printed `.binop`/`.unop`
            m = AST_OP_ALONE.match(raw.rstrip("\n"))
            if m:
                prev = ln - 1
                while prev >= d.start and not lines[prev - 1].strip():
                    prev -= 1
                head = AST_OP_HEAD.search(lines[prev - 1].rstrip()) if prev >= d.start else None
                if head:
                    swaps = AST_BINOP_SWAPS if head.group(1) == "binop" else AST_UNOP_SWAPS
                    nw = swapped_operator(m.group(2), swaps)
                    if nw:
                        cand.append(
                            (
                                m.group(1) + nw + m.group(3) + "\n",
                                f"ast-{head.group(1)}:{m.group(2)}->{nw}",
                            )
                        )
            for m in AST_UNOP.finditer(raw):
                nw = swapped_operator(m.group(2), AST_UNOP_SWAPS)
                if nw:
                    sub_at(m, m.group(1) + nw + m.group(3), f"ast-unop:{m.group(2)}->{nw}")
            for m in AST_POLARITY.finditer(raw):
                nw = "false" if m.group(2) == "true" else "true"
                sub_at(m, m.group(1) + nw, f"ast-polarity:{m.group(2)}->{nw}")
            for m in AST_RET.finditer(raw):
                sub_at(m, "(.expr", "ast-ret->expr")
            for m in AST_EXPR.finditer(raw):
                sub_at(m, "(.ret", "ast-expr->ret")
            for m in AST_INT.finditer(raw):
                v = int(m.group(1))
                for nv in (v + 1, v - 1):
                    # `(.int -1)` is a parse error in Lean, so emitting it produced a
                    # mutant that was scored INVALID ("does not typecheck") when in fact
                    # the operator was malformed. Every off-by-one that crossed zero was
                    # being thrown away that way — a whole class of mutants silently
                    # never tested. Negative literals are parenthesised.
                    lit = f"({nv})" if nv < 0 else f"{nv}"
                    sub_at(m, f"(.int {lit})", f"ast-int:{v}->{nv}")
            for m in AST_BOOL.finditer(raw):
                nw = "false" if m.group(1) == "true" else "true"
                sub_at(m, f"(.bool {nw})", f"ast-bool:{m.group(1)}->{nw}")
            for pat, tag in ((AST_FIELD, "ast-field"), (AST_SETFIELD, "ast-setfield")):
                for m in pat.finditer(raw):
                    alt = next((f for f in fields if f != m.group(2)), None)
                    if alt is None:
                        alt = m.group(2) + "__mutated"
                    sub_at(m, m.group(1) + alt + m.group(3), f"{tag}:{m.group(2)}->{alt}")
            for m in AST_NAME.finditer(raw):
                pool = [n for n in (params + names) if n != m.group(2)]
                if pool:
                    sub_at(
                        m, m.group(1) + pool[0] + m.group(3), f"ast-name:{m.group(2)}->{pool[0]}"
                    )
            for m in AST_ASSIGN.finditer(raw):
                pool = [n for n in (params + names) if n != m.group(2)]
                if pool:
                    sub_at(
                        m, m.group(1) + pool[0] + m.group(3), f"ast-assign:{m.group(2)}->{pool[0]}"
                    )

            # `seq`-branch deletion: a whole statement on its own line, replaced by `.skip`.
            body = raw.strip().rstrip(",")
            trail = ""
            while body.endswith(")") and not _balanced(body):
                body, trail = body[:-1], ")" + trail
            if any(body.startswith(hd) for hd in STMT_HEADS) and _balanced(body):
                indent = raw[: len(raw) - len(raw.lstrip())]
                comma = "," if raw.rstrip().endswith(",") else ""
                cand.append((indent + ".skip" + trail + comma + "\n", "ast-seq-delete"))

            for new, op in cand:
                if new != raw:
                    mutants.append(Mutant(op, ln, raw, new, d.name))
    return mutants


# ---------------------------------------------------------------------------
# build harness
# ---------------------------------------------------------------------------

ERR_RE = re.compile(r"^(?:.*?):(\d+):(\d+):\s*(error|warning)", re.M)


def lake_env():
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    return env


def run_build(root, module, timeout):
    process = None
    timed_out = False
    try:
        process = subprocess.Popen(
            ["lake", "build", module],
            cwd=root,
            env=lake_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        try:
            out, err = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                out, err = process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                # A detached descendant may retain the pipe. Keep cleanup bounded.
                out, err = exc.stdout or b"", exc.stderr or b""
                out = out.decode("utf-8", "replace") if isinstance(out, bytes) else out
                err = err.decode("utf-8", "replace") if isinstance(err, bytes) else err
        return (1 if timed_out else process.returncode), (out or "") + (err or ""), timed_out
    except OSError as exc:
        return 127, str(exc), timed_out
    finally:
        if process is not None:
            # Killing lake alone leaves its Lean compiler alive and able to write
            # stale build artifacts during the subsequent restoration build.
            # macOS answers EPERM, not ESRCH, for a group whose only member is the
            # exited (zombie) leader -- i.e. after every build that finished normally.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            process.wait()
            process.stdout.close()
            process.stderr.close()


# Lean/lake has emitted diagnostics in two shapes across toolchain versions:
#     <path>:<line>:<col>: error: <msg>          (leading position)
#     error: <path>:<line>:<col>: <msg>          (leading severity, Lean 4.30)
# Matching only the first silently returns "no attributable errors" on a modern
# toolchain, which collapses every mutant onto the coarse whole-build fallback and makes
# per-theorem attribution meaningless while still printing a plausible score. Both are
# matched, and `error_lines_sanity` below refuses to let the failure be silent.
_ERR_POS_FIRST = re.compile(r"^(.*?):(\d+):(\d+):\s*error", re.M)
_ERR_SEV_FIRST = re.compile(r"^error:\s*(\S.*?):(\d+):(\d+):", re.M)


def all_error_lines(output, root=None):
    """Positional errors; use canonical paths when attributing a real build."""
    out = []
    for pat in (_ERR_POS_FIRST, _ERR_SEV_FIRST):
        for m in pat.finditer(output):
            path = m.group(1).strip()
            name = (
                os.path.realpath(os.path.join(root, path))
                if root is not None
                else os.path.basename(path)
            )
            out.append((name, int(m.group(2))))
    return out


def error_lines(output, target, root=None):
    """Line numbers carrying an error, restricted to the named file."""
    name = os.path.realpath(target) if root is not None else os.path.basename(target)
    return sorted({line for path, line in all_error_lines(output, root) if path == name})


def error_lines_sanity(outputs):
    """Did this toolchain's diagnostics turn out to be readable?

    `all_error_lines` is the only thing standing between this gate and a meaningless
    score. If Lean changes its diagnostic format again the regexes stop matching, every
    mutant lands in the INCONCLUSIVE bucket, and the gate reports a clean-looking run
    that established nothing -- the same silent failure that once made a 100% score an
    artifact of the harness rather than a property of the specifications.

    The evidence needed to tell those apart is already in hand: the build output of the
    mutants that went unattributed. No probe, no subprocess, no toolchain assumption --
    an earlier version shelled out to `lean`, which cost an invocation per run and, with
    a stubbed `HOME`, was slow enough to starve the stage-deadline tests.

    Returns (status, detail):
      "ok"          -- nothing looked like an unparsed diagnostic;
      "broken"      -- output carries error text that names a file and line, yet neither
                       pattern could parse it. That is a format change, and the score
                       must not stand;
      "unavailable" -- the builds failed without producing anything diagnostic-shaped
                       (a stub, a missing toolchain, a killed process). Absence of
                       evidence, not evidence of breakage.
    """
    # Deliberately looser than the real patterns: something that mentions a .lean file
    # and a line number is a diagnostic, whatever punctuation the toolchain puts around
    # it. If this matches and the strict patterns did not, they have drifted.
    loose = re.compile(r"([^\s:]+\.lean)\D{0,20}?(\d+)", re.M)
    saw_diagnostic_shape = False
    for out in outputs:
        if not out:
            continue
        if all_error_lines(out):
            return "ok", "diagnostics from this run parsed into file/line positions"
        if "error" in out.lower() and loose.search(out):
            saw_diagnostic_shape = True
    if saw_diagnostic_shape:
        sample = next((o for o in outputs if o and "error" in o.lower()), "")
        return "broken", (
            "build output names a .lean file and a line next to an error, but neither "
            "diagnostic pattern could attribute it. Per-theorem attribution is therefore "
            "broken on this toolchain and every mutant would score INCONCLUSIVE.\n"
            f"  sample:\n{sample[-800:]}"
        )
    return "unavailable", (
        "the failing builds produced no diagnostic-shaped output at "
        "all, so there is nothing to calibrate against here"
    )


# ---------------------------------------------------------------------------
# driver
# ---------------------------------------------------------------------------


def find_root(path):
    d = os.path.dirname(os.path.abspath(path))
    while d != "/":
        if os.path.exists(os.path.join(d, "lakefile.toml")) or os.path.exists(
            os.path.join(d, "lakefile.lean")
        ):
            return d
        d = os.path.dirname(d)
    return os.getcwd()


def lean_module(root, p):
    """The lake module name of a source file under the package root."""
    return os.path.splitext(os.path.relpath(p, root))[0].replace(os.sep, ".")


# Signals an operator's `kill`, a CI cancel or a closed terminal deliver. Python turns
# only SIGINT into KeyboardInterrupt by default; a bare SIGTERM ended the process with a
# mutant on disk and the `.mutate-backup` marker still set, so the next run refused to
# start and `differential.py` kept reporting `mutation_in_progress` with no path out.
INTERRUPT_SIGNALS = ("SIGTERM", "SIGHUP")


def _interrupt_on(signum, frame):
    raise KeyboardInterrupt(signal.Signals(signum).name)


def install_signal_handlers():
    """Route INTERRUPT_SIGNALS through KeyboardInterrupt so the `finally` blocks in
    `main` restore the source. Returns the previous handlers for `restore_signal_handlers`;
    off the main thread (where the interpreter forbids installing handlers) it installs
    nothing and returns an empty map."""
    previous = {}
    for name in INTERRUPT_SIGNALS:
        signum = getattr(signal, name, None)
        if signum is None:
            continue
        try:
            previous[signum] = signal.signal(signum, _interrupt_on)
        except ValueError:
            pass
    return previous


def restore_signal_handlers(previous):
    for signum, handler in previous.items():
        signal.signal(signum, handler)


def recover(model):
    """Put each `<file>.mutate-backup` of `model` back and remove the marker.

    Returns `[(path, action)]` for every file that HAD a backup: action is "restored"
    when the backup differed from the file (a mutant was live), or "marker-removed"
    when the text already matched and only the stale marker was blocking the next run.
    Files with no backup are not listed; an empty result means nothing to recover."""
    done = []
    for p in model:
        backup = p + ".mutate-backup"
        if not os.path.exists(backup):
            continue
        with open(backup, "rb") as f:
            saved = f.read()
        current = None
        if os.path.exists(p):
            with open(p, "rb") as f:
                current = f.read()
        if saved != current:
            with open(p, "wb") as f:
                f.write(saved)
            done.append((p, "restored"))
        else:
            done.append((p, "marker-removed"))
        os.remove(backup)
    return done


def restore_status(exit_code, timed_out, inconclusive):
    """The report's top-level `status` after the restore build.

    A restore build that timed out is not a restore build that failed: the restored
    source may well compile, it just did not finish inside the bound. Conflating the two
    under RESTORE_FAILED told the operator the tree was broken when it was merely
    unverified, so the timeout gets its own status. `exit_code` is consulted only when
    `timed_out` is false, because `run_build` reports 1 for a timeout as well."""
    if timed_out:
        return "RESTORE_TIMEOUT"
    if exit_code:
        return "RESTORE_FAILED"
    return "INCONCLUSIVE" if inconclusive else "OK"


def rank_survivors(report, args, root, file_lines, file_decls, path):
    """Annotate every surviving mutant with `difference_rate`, `sample`, `domain`.

    Verdicts and scores in `report` are not touched. A survivor that cannot be estimated is
    kept, with `difference_rate: null` and the reason."""
    domains, sources = vacuity_rank.load_domains(args.rank_domain)
    domain_note = "recorded cases: " + ", ".join(
        f"{s['file']} ({s['cases']} cases)" for s in sources
    )
    env = lake_env()
    has_inits = any("moduleInits" in "".join(ls) for ls in file_lines.values())
    deadline = time.monotonic() + args.rank_timeout
    distinct = {}
    for t, th in report["theorems"].items():
        for sv in th["survivors"]:
            key = (sv["decl"], sv["line"], sv["op"], sv.get("part"))
            distinct.setdefault(key, {"sv": sv, "theorems": []})["theorems"].append(t)
    items = []
    for key, entry in distinct.items():
        sv = entry["sv"]
        part = sv.get("part")
        fpath = os.path.join(root, part) if part else path
        lines, decls = file_lines.get(fpath), file_decls.get(fpath)
        item = {
            "decl": sv["decl"],
            "line": sv["line"],
            "op": sv["op"],
            "part": part,
            "theorems": entry["theorems"],
            "before": sv["before"],
            "after": sv["after"],
        }
        try:
            if lines is None:
                raise ValueError(f"mutated file {fpath} is not part of the model")
            if lines[sv["line"] - 1].rstrip() != sv["before"]:
                raise ValueError(
                    "the report's `before` text is not at that line of the "
                    "current source (stale report)"
                )
            decl = next(d for d in decls if d.name == sv["decl"])
            orig_text = vacuity_rank.decl_text(lines, decl)
            fname = vacuity_rank.func_name(orig_text)
            mut_text = vacuity_rank.rename_def(
                vacuity_rank.decl_text(lines, decl, sv["line"], sv["after"] + "\n"), sv["decl"]
            )
            remaining = int(deadline - time.monotonic())
            if remaining <= 0:
                raise ValueError(f"wall-time cap {args.rank_timeout}s reached before this survivor")
            res = vacuity_rank.estimate(
                root,
                args.module,
                args.rank_fuel,
                has_inits,
                sv["decl"],
                mut_text,
                fname,
                domains,
                domain_note,
                args.rank_max_samples,
                remaining,
                env,
                args.seed,
            )
        except (ValueError, StopIteration) as exc:
            res = {
                "domain": domain_note,
                "sample": {"cap": args.rank_max_samples},
                "vacuity": "not-estimable",
                "difference_rate": None,
                "reason": str(exc) or "declaration not found",
            }
        item.update(res)
        items.append(item)
    ordered = vacuity_rank.rank(items)
    fields = ("difference_rate", "sample", "domain", "vacuity", "rank", "reason")
    by_key = {(i["decl"], i["line"], i["op"], i["part"]): i for i in ordered}
    for th in report["theorems"].values():
        for sv in th["survivors"]:
            it = by_key[(sv["decl"], sv["line"], sv["op"], sv.get("part"))]
            sv.update({k: it[k] for k in fields if k in it})
    for rec in report["mutants"]:
        it = by_key.get((rec["decl"], rec["line"], rec["op"], rec.get("part")))
        if it and isinstance(rec.get("verdict"), dict) and "survived" in rec["verdict"].values():
            rec.update({k: it[k] for k in fields if k in it})
    report["survivor_ranking"] = {
        "order": "ascending difference_rate; lowest = survived while changing the result on the "
        "fewest inputs = highest vacuity risk; not-estimable last",
        "domain": domain_note,
        "max_samples": args.rank_max_samples,
        "wall_time_cap_s": args.rank_timeout,
        "fuel": args.rank_fuel,
        "seed": args.seed,
        "survivors": ordered,
        "untested_theorems": [
            {
                "theorem": t,
                "reason": "no mutant of its subject ran (verdict UNTESTED), so there "
                "is no survivor to rank",
            }
            for t, th in report["theorems"].items()
            if th.get("verdict") == "UNTESTED"
        ],
    }
    print("\n" + vacuity_rank.table(ordered))
    for u in report["survivor_ranking"]["untested_theorems"]:
        print(f"  --  NOT ESTIMABLE  theorem {u['theorem']}: {u['reason']}")
    print(
        f"  (domain: {domain_note}; cap {args.rank_max_samples} cases/survivor, "
        f"wall-time cap {args.rank_timeout}s, fuel {args.rank_fuel}; "
        f"a rate is over this domain only. No verdict or score was changed.)"
    )
    return ordered


def main():
    # Installed before anything is parsed or written so that no window exists in which
    # a SIGTERM can bypass the restore path; put back on the way out so a caller that
    # imports this module (the test suite) keeps its own handlers.
    previous = install_signal_handlers()
    try:
        return _main()
    finally:
        restore_signal_handlers(previous)


def _main():
    ap = argparse.ArgumentParser(description="Lean source-level mutation gate")
    ap.add_argument("lean_file")
    ap.add_argument(
        "module",
        nargs="?",
        default=None,
        help="module that was mutated (required unless --recover)",
    )
    ap.add_argument(
        "--recover",
        action="store_true",
        help="no mutation: copy each <file>.mutate-backup left by an interrupted "
        "run back over its file, remove the marker, and exit 0 (1 if there "
        "is nothing to recover). Rebuild afterwards.",
    )
    ap.add_argument(
        "--restore-timeout",
        type=int,
        default=None,
        help="seconds allowed for the restore build of the original source after "
        "the last mutant (default: 3x --timeout). A timeout is reported as "
        "status RESTORE_TIMEOUT, not RESTORE_FAILED.",
    )
    ap.add_argument("--theorems", default=None, help="comma-separated theorem names")
    ap.add_argument(
        "--spec-file",
        default=None,
        help="file holding the THEOREMS, if different from the file being "
        "mutated (the translated-module case: mutate "
        "Autoform/Generated/X.lean, gate Autoform/Specs/XSpec.lean)",
    )
    ap.add_argument(
        "--spec-module",
        default=None,
        help="module to rebuild; defaults to <module>. With --spec-file this "
        "must be the module that CONTAINS the theorems, so that a "
        "surviving mutant means the theorem really did not notice.",
    )
    ap.add_argument(
        "--decls",
        default=None,
        help="comma-separated definition names to restrict the mutation "
        "population to. Use it to point the gate at the functions the "
        "theorems are ABOUT: mutants of other functions survive by "
        "construction and measure coverage, not vacuity.",
    )
    ap.add_argument(
        "--subject",
        default=None,
        help="theorem-to-subject map, 'thm=decl[+decl];thm=decl'. A theorem's "
        "mutation score is then computed over mutants of the functions it "
        "is ABOUT — the vacuity question — while the score over the whole "
        "mutant population is reported separately as coverage. Without "
        "this the two are conflated and every theorem looks weak simply "
        "because most mutants are in functions it never mentions.",
    )
    ap.add_argument("--spec-report", help="use proved specification subjects from synth_specs.py")
    ap.add_argument(
        "--generated",
        action="store_true",
        help="force the translated-module operators (auto-enabled for files "
        "under Autoform/Generated/)",
    )
    ap.add_argument(
        "--targeted-parts",
        action="store_true",
        help="per mutant of decl F, build only the spec part module(s) holding the "
        "theorems whose --subject is F (serially, one `lake build` each) "
        "instead of --spec-module. Measures the on-subject score only; "
        "cross-subject coverage is not measured. Baseline and restore still "
        "build --spec-module. Needs --subject or --spec-report.",
    )
    ap.add_argument("--max-mutants", type=int, default=20)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--json", dest="json_path", default="mutation.json")
    ap.add_argument("--seed", type=int, default=20260819)
    ap.add_argument(
        "--rank-survivors",
        action="store_true",
        help="after the gate, rank each surviving mutant by the fraction of a "
        "stated input domain on which its result differs from the original's "
        "(lowest = most alarming). Needs --rank-domain. Changes no verdict.",
    )
    ap.add_argument(
        "--rank-existing",
        metavar="REPORT",
        help="rank the survivors of a finished report (no build, no mutation); "
        "writes the augmented report to --json, which must differ from REPORT",
    )
    ap.add_argument(
        "--rank-domain",
        action="append",
        default=[],
        metavar="CASES.json",
        help="case file(s) in scripts/differential.py record format "
        "(conformance.json qualifies); repeatable",
    )
    ap.add_argument(
        "--rank-max-samples",
        type=int,
        default=vacuity_rank.DEFAULT_MAX_SAMPLES,
        help="cap on cases per survivor (default %(default)s)",
    )
    ap.add_argument(
        "--rank-timeout",
        type=int,
        default=vacuity_rank.DEFAULT_TIMEOUT,
        help="total wall-clock cap in seconds for all ranking (default %(default)s)",
    )
    ap.add_argument("--rank-fuel", type=int, default=vacuity_rank.DEFAULT_FUEL)
    args = ap.parse_args()
    if (args.rank_survivors or args.rank_existing) and not args.rank_domain:
        ap.error("--rank-survivors/--rank-existing need at least one --rank-domain file")
    if args.module is None and not args.recover:
        ap.error("the module name is required unless --recover is given")
    if args.restore_timeout is None:
        args.restore_timeout = 3 * args.timeout

    random.seed(args.seed)
    path = os.path.abspath(args.lean_file)
    root = find_root(path)

    # A sharded translated module (`render_lean.py --shard-functions`) keeps its
    # definitions in part files the root imports; the mutation population is all of them.
    if "Autoform/Generated/" in path.replace(os.sep, "/"):
        model = [os.path.abspath(str(p)) for p in generated_module.model_files(path)]
    else:
        model = [path]
    sharded = len(model) > 1

    if args.recover:
        done = recover(model)
        for p, action in done:
            print(
                f"restored {p} from its .mutate-backup"
                if action == "restored"
                else f"{p} already matched its .mutate-backup; removed the stale marker"
            )
        if not done:
            print("nothing to recover: no .mutate-backup beside " + ", ".join(model))
            return 1
        print(
            "recovered. Any .olean built while the mutant was live is suspect: run "
            "`lake build <module>` before trusting the tree."
        )
        return 0

    originals = {}
    for p in model:
        with open(p, "r", encoding="utf-8") as f:
            originals[p] = f.read()
    file_lines = {p: originals[p].splitlines(keepends=True) for p in model}
    file_decls = {p: parse_decls(file_lines[p]) for p in model}
    decls = file_decls[path]
    model_decls = [d for p in model for d in file_decls[p]]

    if args.rank_existing:
        if os.path.abspath(args.json_path) == os.path.abspath(args.rank_existing):
            ap.error(
                "--json must differ from --rank-existing: the finished report is not rewritten"
            )
        with open(args.rank_existing, encoding="utf-8") as stream:
            prior = json.load(stream)
        rank_survivors(prior, args, root, file_lines, file_decls, path)
        with open(args.json_path, "w", encoding="utf-8") as f:
            json.dump(prior, f, indent=2)
        print(f"wrote {os.path.abspath(args.json_path)}")
        return 0

    # Where do the theorems live? Same file by default; a separate file when the subject
    # is a machine-generated module, which by construction contains no theorems at all.
    spec_path = os.path.abspath(args.spec_file) if args.spec_file else path
    spec_base = os.path.basename(spec_path)
    # A split specification module (`synth_specs.py --split-gb`) keeps its theorems in
    # `<M>/PartN.lean` files the umbrella imports; the gate reads all of them, and an
    # error in any of them is a theorem noticing (never a "foreign" failure).
    spec_paths = [os.path.abspath(str(p)) for p in generated_module.spec_files(spec_path)]
    spec_file_decls = {}
    if spec_path == path:
        spec_decls = decls
        spec_file_decls[spec_path] = decls
    else:
        spec_decls = []
        for sp in spec_paths:
            with open(sp, "r", encoding="utf-8") as f:
                spec_file_decls[sp] = parse_decls(f.read().splitlines(keepends=True))
            spec_decls += spec_file_decls[sp]
    build_module = args.spec_module or args.module
    generated = args.generated or ("Autoform/Generated/" in path.replace(os.sep, "/"))
    # Which file holds each theorem, so a targeted run can name the part module to build.
    thm_file = {
        d.name: sp for sp, ds in spec_file_decls.items() for d in ds if d.kind in THEOREM_KINDS
    }
    # Part module names are derived from file paths; if the umbrella's own derived name
    # is not the module the baseline builds, the derived part names cannot be trusted
    # either, and every targeted build would fail as an unattributable missing module.
    if args.targeted_parts and lean_module(root, spec_path) != build_module:
        ap.error("--targeted-parts needs --spec-module to be the module of --spec-file")

    if args.spec_report:
        with open(args.spec_report, encoding="utf-8") as stream:
            evidence = json.load(stream)
        if (
            not evidence.get("build_clean")
            or args.module != "Autoform.Generated." + evidence.get("module", "")
            or build_module != "Autoform.SpecsGen." + evidence.get("module", "")
        ):
            ap.error("specification report does not match the built subject and proof module")
        bindings = evidence.get("artifact_hashes", {})
        if bindings.get("model") != generated_module.model_digest(path) or bindings.get(
            "proof"
        ) != generated_module.spec_digest(spec_path):
            ap.error("specification report does not match the current model and proof source")
        proven = [s for s in evidence.get("specs", []) if s.get("proved") and s.get("definition")]
        if not proven:
            ap.error("specification report has no proved subjects")
        known_defs = {d.name for d in model_decls if d.kind in DEF_KINDS}
        known_theorems = {d.name for d in spec_decls if d.kind in THEOREM_KINDS}
        if any(s["definition"] not in known_defs or s["id"] not in known_theorems for s in proven):
            ap.error("specification report names a missing definition or theorem")
        args.theorems = args.theorems or ",".join(s["id"] for s in proven)
        args.subject = args.subject or ";".join(s["id"] + "=" + s["definition"] for s in proven)
        args.decls = args.decls or ",".join(sorted({s["definition"] for s in proven}))

    if args.theorems:
        targets = [t.strip() for t in args.theorems.split(",") if t.strip()]
    else:
        targets = [d.name for d in spec_decls if d.kind in THEOREM_KINDS]
    if not targets:
        print("no theorems found; nothing to gate.")
        return 2

    tmap = {d.name: d for d in spec_decls if d.kind in THEOREM_KINDS and d.name in targets}
    missing = [t for t in targets if t not in tmap]
    for t in missing:
        print(f"warning: theorem {t!r} not found in {spec_base}")
    targets = [t for t in targets if t in tmap]
    if not targets:
        return 2

    subject = {}
    if args.subject:
        for entry in args.subject.split(";"):
            if "=" in entry:
                t, ds = entry.split("=", 1)
                subject[t.strip()] = [d.strip() for d in ds.split("+") if d.strip()]
    if args.targeted_parts and not subject:
        ap.error(
            "--targeted-parts needs --subject or --spec-report: without a subject map "
            "there is no way to know which part a mutant's theorems live in"
        )
    # Targeted mode builds, for a mutant of F, exactly the part modules holding a theorem
    # about F, in spec import order, each once. Every part's theorems evaluate callees
    # through the full program table, so a mutant of G CAN kill a theorem about F in
    # another part; targeted mode deliberately does not observe those cross-subject kills.
    # They feed only coverage, which is therefore reported as not measured. The on-subject
    # score stays complete, because every part holding a theorem about F is built for
    # every mutant of F.
    modules_of = {}
    for t in targets:
        for d in subject.get(t, []):
            module = lean_module(root, thm_file[t])
            if module not in modules_of.setdefault(d, []):
                modules_of[d].append(module)
    order = {lean_module(root, sp): i for i, sp in enumerate(spec_paths)}
    for d in modules_of:
        modules_of[d].sort(key=lambda m: order.get(m, len(order)))
    if args.targeted_parts:
        # A theorem with no subject would be scored over every mutant, but targeted mode
        # builds its part only when it happens to share one with some subject's theorem;
        # whatever score came out would describe that accident, not the theorem.
        for t in [t for t in targets if t not in subject]:
            print(f"warning: --targeted-parts: theorem {t!r} has no --subject entry; not gated")
        targets = [t for t in targets if t in subject]
        if not targets:
            return 2

    # Safety net: a mutation run that is interrupted (or killed by an impatient operator)
    # otherwise leaves a mutant on disk, where a concurrent commit can capture it. The
    # backup is written once, before anything is touched, and removed on a clean exit.
    backups = []
    for p in model:
        backup = p + ".mutate-backup"
        try:
            with open(backup, "x", encoding="utf-8") as f:
                f.write(originals[p])
        except FileExistsError:
            for owned in backups:
                os.remove(owned)
            print(
                "REFUSING TO MUTATE: existing backup may belong to an active or interrupted run: "
                + backup
            )
            return 2
        backups.append(backup)

    backup_owned = True

    def restore_source():
        nonlocal backup_owned
        if backup_owned:
            for p in model:
                with open(p, "w", encoding="utf-8") as stream:
                    stream.write(originals[p])
            for backup in backups:
                if os.path.exists(backup):
                    os.remove(backup)
            backup_owned = False

    # Cover candidate generation and the baseline too: an interrupt before the
    # mutation loop must not strand its exclusive backup marker.
    try:
        all_mutants = []
        for p in model:
            for mutant in (
                gen_mutants_generated(file_lines[p], file_decls[p])
                if generated
                else gen_mutants(file_lines[p], file_decls[p])
            ):
                mutant.file = p
                if sharded:
                    mutant.part = os.path.relpath(p, root)
                all_mutants.append(mutant)
        if args.decls:
            keep = {d.strip() for d in args.decls.split(",") if d.strip()}
            all_mutants = [m for m in all_mutants if m.decl in keep]
            missing = keep - {m.decl for m in all_mutants}
            for d in sorted(missing):
                print(f"warning: no mutant generated for declaration {d!r}")
        if args.targeted_parts:
            # A mutant of a declaration no gated theorem is about has nothing to build in
            # targeted mode, so it would survive by construction and say nothing.
            unbuilt = sorted({m.decl for m in all_mutants if m.decl not in modules_of})
            for d in unbuilt:
                print(
                    f"warning: --targeted-parts: no gated theorem has subject {d!r}; "
                    f"its mutants are dropped"
                )
            all_mutants = [m for m in all_mutants if m.decl in modules_of]
        random.shuffle(all_mutants)
        # Spend the first round on distinct subjects. A global shuffle let a large
        # function consume the entire budget while other proved subjects went untested.
        first, rest, seen_subjects = [], [], set()
        for mutant in all_mutants:
            if mutant.decl not in seen_subjects:
                first.append(mutant)
                seen_subjects.add(mutant.decl)
            else:
                rest.append(mutant)
        mutants = (first + rest)[: args.max_mutants]

        print(f"file      : {path}")
        print(f"module    : {args.module}")
        print(
            f"operators : {'translated-module (AST literal)' if generated else 'Lean definition'}"
        )
        if spec_path != path:
            print(
                f"spec file : {spec_path}"
                + (f" (+ {len(spec_paths) - 1} split part file(s))" if len(spec_paths) > 1 else "")
            )
            print(
                f"built     : {build_module}"
                + (
                    " (baseline and restore; each mutant builds only its subject's parts)"
                    if args.targeted_parts
                    else ""
                )
            )
        print(f"theorems  : {', '.join(targets)}")
        print(f"mutants   : {len(mutants)} of {len(all_mutants)} generated\n")

        print("baseline build ...", flush=True)
        rc, out, to = run_build(root, build_module, args.timeout)
        if rc != 0:
            print("BASELINE FAILS TO BUILD -- fix the file first.")
            print(out[-2000:])
            # A gate that cannot run must leave a record saying so. Returning with no JSON
            # is indistinguishable, downstream, from a gate that was never asked to run, and
            # a missing artifact reads as "nothing to report" rather than "the subject does
            # not compile". The report is written with an explicit failure status and no
            # theorem scores at all, so nothing can mistake it for evidence.
            with open(args.json_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "file": path,
                        "module": args.module,
                        "spec_file": spec_path if spec_path != path else None,
                        "spec_module": build_module,
                        "status": "BASELINE_FAILED",
                        "reason": "the module under test does not build before any "
                        "mutation is applied; no mutation verdict is possible",
                        "build_tail": out[-4000:],
                        "theorems": {},
                        "mutants": [],
                    },
                    f,
                    indent=2,
                )
            print(f"wrote {os.path.abspath(args.json_path)} (status BASELINE_FAILED)")
            restore_source()
            return 3
        print("baseline ok\n")

        stats = {t: {"killed": 0, "survived": 0, "survivors": []} for t in targets}
        invalid, records, coarse, inconclusive, pinned = 0, [], 0, 0, 0

        try:
            for i, mut in enumerate(mutants, 1):
                new_lines = list(file_lines[mut.file])
                new_lines[mut.line - 1] = mut.new
                with open(mut.file, "w", encoding="utf-8") as f:
                    f.write("".join(new_lines))

                # One `lake build` per module, never several targets in one invocation:
                # lake would build them in parallel, which is the memory pressure targeted
                # mode exists to avoid. Default mode is the single umbrella build.
                modules = modules_of[mut.decl] if args.targeted_parts else [build_module]
                outputs, codes, built, any_timeout = [], [], [], False
                for module in modules:
                    rc, out, timed_out = run_build(root, module, args.timeout)
                    # A failure that names no source position is not a verdict: it is lock
                    # contention, a half-written dependency, or a missing `.olean` from a
                    # concurrent build. Retry before believing it — otherwise the gate reports a
                    # kill for a theorem that was never even elaborated.
                    for _ in range(2):
                        if rc == 0 or timed_out or all_error_lines(out):
                            break
                        rc, out, timed_out = run_build(root, module, args.timeout)
                    built.append(module)
                    outputs.append(out)
                    codes.append(rc)
                    any_timeout = any_timeout or timed_out
                    # A timeout is already inconclusive, and an error in the mutated file
                    # means the mutant itself is ill-typed: no further part can change
                    # either verdict, so building one would only cost time.
                    if timed_out or error_lines(out, mut.file, root):
                        break
                # The attribution below reads positions per file, so the concatenated
                # output of several part builds attributes exactly as one umbrella build.
                rc = next((c for c in codes if c), 0)
                out = "\n".join(outputs)
                timed_out = any_timeout
                # Keep every mutant's full build output when asked: a run where every
                # mutant "survives" is indistinguishable from a build that never saw the
                # mutant unless the output is on disk (AUTOFORM_MUTATE_LOG_DIR).
                log_dir = os.environ.get("AUTOFORM_MUTATE_LOG_DIR")
                if log_dir:
                    os.makedirs(log_dir, exist_ok=True)
                    with open(
                        os.path.join(log_dir, f"mutant-{i:03d}.log"), "w", encoding="utf-8"
                    ) as f:
                        f.write(
                            f"# {mut.op} L{mut.line} ({mut.decl}) rc={rc} timed_out={timed_out}\n"
                        )
                        f.write(f"# old: {mut.old.rstrip()}\n# new: {mut.new.rstrip()}\n\n")
                        f.write(out)
                # Errors in the *mutated* file mean the mutant is not well-typed; errors in
                # the *spec* file mean a theorem noticed. When the two are the same file
                # these collapse to the original behaviour.
                # Put this part back before the next mutant lands in another one.
                with open(mut.file, "w", encoding="utf-8") as f:
                    f.write(originals[mut.file])
                errs = error_lines(out, mut.file, root)
                spec_hits = (
                    [(mut.file, l) for l in errs]
                    if spec_path == mut.file
                    else [(sp, l) for sp in spec_paths for l in error_lines(out, sp, root)]
                )
                spec_errs = [l for _, l in spec_hits]
                # Errors in files that are neither the mutated file nor the spec file are
                # somebody else's problem: a broken dependency, a concurrent edit, a stale
                # cache. Counting such a build failure as a "kill" would credit the theorem
                # with catching a bug it never saw — the exact self-deception this gate
                # exists to prevent — so those mutants are reported INCONCLUSIVE and left
                # out of the score entirely.
                own = {os.path.realpath(mut.file)} | {os.path.realpath(sp) for sp in spec_paths}
                foreign = [l for l in all_error_lines(out, root) if l[0] not in own]
                hit_defs = {
                    decl_at(file_decls[mut.file], l).name
                    for l in errs
                    if decl_at(file_decls[mut.file], l)
                    and decl_at(file_decls[mut.file], l).kind in DEF_KINDS
                }
                hit_thms = {
                    decl_at(spec_file_decls[sp], l).name
                    for sp, l in spec_hits
                    if decl_at(spec_file_decls[sp], l)
                    and decl_at(spec_file_decls[sp], l).kind in THEOREM_KINDS
                }
                # An error in the spec file that lands on no theorem is (almost always) a
                # `#guard_msgs` pin: the mutant WAS caught, but not by a theorem. Crediting it
                # to every theorem would be the coarse fallback wearing a disguise, so it is
                # recorded separately and changes no theorem's score.
                pin_only = bool(spec_errs) and not hit_thms

                rec = mut.to_json()
                rec["built_modules"] = built
                if timed_out or (rc != 0 and (foreign or not hit_defs and not hit_thms)):
                    rec["verdict"] = "inconclusive"
                    rec["timeout"] = timed_out
                    rec["reason"] = (
                        "build timed out"
                        if timed_out
                        else "dependency failed"
                        if foreign
                        else "unattributed build failure"
                    )
                    rec["foreign_errors"] = sorted({f for f, _ in foreign})
                    rec["build_tail"] = out[-600:]
                    if not foreign and not timed_out:
                        coarse += 1
                        rec["attribution"] = "unattributed"
                    inconclusive += 1
                    print(
                        f"[{i}/{len(mutants)}] INCONCL. {mut.op:22s} L{mut.line} ({mut.decl}) "
                        f"— {rec['reason']}; no theorem credited"
                    )
                elif rc != 0 and hit_defs:
                    # the mutation broke the definition itself: not a behavioural bug
                    rec["verdict"] = "invalid"
                    invalid += 1
                    print(
                        f"[{i}/{len(mutants)}] INVALID  {mut.op:22s} L{mut.line} ({mut.decl}) "
                        f"— mutant does not typecheck"
                    )
                else:
                    rec["verdict"] = {}
                    rec["timeout"] = timed_out
                    if pin_only:
                        rec["caught_by_pins"] = True
                        pinned += 1
                    # A theorem whose module was not built neither noticed nor missed the
                    # mutant; it is recorded as such and counted in neither column.
                    built_thms = {
                        t
                        for t in targets
                        if not args.targeted_parts or lean_module(root, thm_file[t]) in built
                    }
                    for t in targets:
                        if t not in built_thms:
                            rec["verdict"][t] = "not-built"
                            continue
                        # Only a diagnostic in this theorem establishes a detected
                        # mutation. A timeout or infrastructure failure proves nothing.
                        dead = t in hit_thms
                        if dead:
                            stats[t]["killed"] += 1
                        else:
                            stats[t]["survived"] += 1
                            stats[t]["survivors"].append(mut.to_json())
                        rec["verdict"][t] = "killed" if dead else "survived"
                    tag = ",".join(
                        f"{t}={v}" for t, v in rec["verdict"].items() if v != "not-built"
                    )
                    # With a subject map the gate holds theorems about OTHER subjects,
                    # which a mutant of this one is not expected to kill; the mark says
                    # whether the mutant's own gate caught it, as the on-subject score
                    # does. (The CommonsLang3 log read 47 KILLED of 161 while 96 theorems
                    # scored HAS TEETH, because every part-mate's survival was counted
                    # against it.) This applies whenever a subject map exists, not only
                    # under --targeted-parts: the default umbrella build with --subject
                    # printed the same misleading mark for the same reason.
                    gated = (
                        [t for t in built_thms if mut.decl in subject.get(t, [])]
                        if subject
                        else built_thms
                    )
                    mark = (
                        "KILLED "
                        if gated and all(rec["verdict"][t] == "killed" for t in gated)
                        else "SURVIVED"
                    )
                    print(
                        f"[{i}/{len(mutants)}] {mark} {mut.op:22s} L{mut.line} ({mut.decl}) {tag}"
                    )
                records.append(rec)
        finally:
            restore_source()
            # On interruption the caller must rebuild before accepting evidence. Starting
            # another compiler while unwinding would delay cancellation and leak a new
            # process session if an outer deadline escalates to SIGKILL.
            if sys.exc_info()[0] is None:
                # The restore build gets its own bound: it rebuilds the whole umbrella from
                # a cold cache, which with --targeted-parts no mutant build ever did, so the
                # per-mutant --timeout is the wrong yardstick for it.
                restored_code, restored_output, restored_timeout = run_build(
                    root, build_module, args.restore_timeout
                )

        print("\n=== mutation score ===")
        # `module` is the module that was MUTATED, not the one that was rebuilt: scripts/sacm.py
        # attributes G4 (specification non-vacuity) by this field, and the claim being supported
        # is a claim about the subject of the mutations.
        status = restore_status(restored_code, restored_timeout, inconclusive)
        report = {
            "file": path,
            "module": args.module,
            "seed": args.seed,
            "status": status,
            "restored_build": {
                "exit_code": restored_code,
                "timeout": restored_timeout,
                "timeout_s": args.restore_timeout,
                "status": status if status.startswith("RESTORE_") else "OK",
                "build_tail": restored_output[-2000:] if restored_code else "",
            },
            "operators": "generated-ast" if generated else "lean-def",
            "spec_file": spec_path if spec_path != path else None,
            "spec_module": build_module,
            "build_scope": "targeted-parts" if args.targeted_parts else "spec-module",
            "decls": sorted({m.decl for m in mutants}),
            "mutants_generated": len(all_mutants),
            "mutants_run": len(mutants),
            "invalid": invalid,
            "inconclusive": inconclusive,
            "theorems": {},
            "mutants": records,
        }
        if args.targeted_parts:
            report["targeted_modules"] = {
                d: modules_of[d] for d in sorted({m.decl for m in mutants})
            }
        if args.subject:
            report["subject_map"] = subject
        # Cross-subject kills were never observed in targeted mode (see `modules_of`), so a
        # coverage figure would be a lower bound passed off as a measurement.
        coverage_note = (
            (
                "not measured (build_scope targeted-parts: only the mutated "
                "subject's own part(s) were built)"
            )
            if args.targeted_parts
            else None
        )
        if coverage_note:
            print(f"(coverage {coverage_note})")

        exit_code = 2 if inconclusive or restored_code or restored_timeout else 0
        for t in targets:
            k, s = stats[t]["killed"], stats[t]["survived"]
            coverage = None if coverage_note else (k / (k + s)) if (k + s) else 0.0
            if t in subject:
                # "not-built" is excluded so that a record can only count against a theorem
                # whose module actually saw the mutant (default mode never writes it).
                on = [
                    r
                    for r in records
                    if isinstance(r.get("verdict"), dict)
                    and r["decl"] in subject[t]
                    and r["verdict"][t] != "not-built"
                ]
                ok = sum(1 for r in on if r["verdict"][t] == "killed")
                k, s = ok, len(on) - ok
            score = (k / (k + s)) if (k + s) else 0.0
            unknown = sum(
                1
                for r in records
                if r.get("verdict") == "inconclusive"
                and (t not in subject or r["decl"] in subject[t])
            )
            if unknown:
                verdict = "INCONCLUSIVE"
                exit_code = 2
            elif (k + s) == 0:
                verdict = "UNTESTED"
                exit_code = 2
            else:
                verdict = "HAS TEETH" if score == 1.0 else ("WEAK" if score > 0 else "VACUOUS")
            scope = "on-subject" if t in subject else "all-mutants"
            print(
                f"{t}: killed {k}, survived {s}  score {score:.2%} ({scope})  "
                f"[{verdict}]"
                + (f"  coverage {coverage:.2%}" if t in subject and coverage is not None else "")
            )
            if t in subject:
                stats[t]["survivors"] = [
                    r for r in stats[t]["survivors"] if r["decl"] in subject[t]
                ]
            for sv in stats[t]["survivors"]:
                print(f"    survivor: {sv['decl']} L{sv['line']} [{sv['op']}]")
                print(f"      - {sv['before']}")
                print(f"      + {sv['after']}")
            report["theorems"][t] = {
                "killed": k,
                "survived": s,
                "score": score,
                "inconclusive": unknown,
                "scope": scope,
                "coverage_score": coverage,
                "verdict": verdict,
                "survivors": stats[t]["survivors"],
            }
            if coverage_note:
                report["theorems"][t]["coverage_reason"] = coverage_note
            if s:
                exit_code = 1
        if invalid:
            print(f"({invalid} mutants discarded: they broke the definition's own typechecking)")
        if inconclusive:
            print(
                f"({inconclusive} mutants INCONCLUSIVE: timeout or unattributed/dependency "
                f"failure. They are excluded from the score and prevent this gate passing.)"
            )
        if coarse:
            print(
                f"WARNING: {coarse} mutant(s) failed without an attributable diagnostic; "
                f"no theorem was credited."
            )
            # Two very different things produce that warning: mutants that genuinely
            # failed without a position, or a diagnostic format this gate can no longer
            # read. Only the second invalidates the whole run, and it is only worth the
            # cost of a probe once something has actually gone unattributed -- when every
            # mutant was attributed, attribution demonstrably works.
            status, detail = error_lines_sanity(
                [r.get("build_tail", "") for r in records if r.get("attribution") == "unattributed"]
            )
            report["attribution_calibration"] = {"status": status, "detail": detail}
            if status == "broken":
                print(f"DIAGNOSTIC ATTRIBUTION IS BROKEN: {detail}")
                report["status"] = "ATTRIBUTION_BROKEN"
                report["reason"] = (
                    "the error-line regexes do not match this toolchain's "
                    "diagnostics, so no mutant could be credited to a "
                    "theorem; any score here is an artifact of the harness"
                )
                exit_code = 3
            elif status == "unavailable":
                print(f"(could not calibrate the diagnostic format: {detail.splitlines()[0]})")
        if restored_timeout:
            print(
                f"RESTORE TIMED OUT: the original source was restored, but its build did not "
                f"finish within --restore-timeout {args.restore_timeout}s. The verdicts above "
                f"stand; the tree's build state is unverified until you run "
                f"`lake build {build_module}`."
            )
        elif restored_code:
            print("RESTORE FAILED: the original source was restored, but its build did not pass.")
        if pinned:
            print(
                f"({pinned} mutant(s) were caught by a `#guard_msgs` pin rather than by any "
                f"theorem. Pins are real detection, but they are not proofs, so they are "
                f"reported here and credited to NO theorem's score.)"
            )
        report["coarse_attributions"] = coarse
        report["caught_by_pins_only"] = pinned
        if args.rank_survivors:
            # After every verdict is final and the source is restored; adds fields only.
            rank_survivors(report, args, root, file_lines, file_decls, path)

        with open(args.json_path, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
        print(f"\nwrote {os.path.abspath(args.json_path)}")
        return exit_code
    finally:
        restore_source()


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt as exc:
        # `_interrupt_on` names the signal; a real Ctrl-C carries no argument.
        name = exc.args[0] if exc.args and isinstance(exc.args[0], str) else None
        print(
            "\ninterrupted"
            + (f" ({name})" if name else "")
            + ": a live mutant, if any, was put back from its .mutate-backup",
            file=sys.stderr,
        )
        signum = getattr(signal, name, None) if name else None
        sys.exit(128 + int(signum) if signum is not None else 130)
