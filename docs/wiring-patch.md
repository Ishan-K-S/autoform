# Wiring patch: CharLiteralSpec, VariadicSpec, TestFixturePython

Status: applied. The two `import` lines in section (b) are in `Autoform.lean` and `Autoform/CI.lean`. With a Lean 4.30.0-rc1 toolchain, `lake build Autoform.Specs.CharLiteralSpec Autoform.Specs.VariadicSpec` completes (warnings only) and `scripts/audit_all.py --strict --module Autoform.Specs.<M>` reports no extra axioms and a clean `leanchecker --fresh` replay for both. `Autoform.NLModel.TestFixturePython` is deliberately left unwired (test-only, see (a)); `scripts/check_wiring.py` still lists it. The text below is the audit as written before the change: its "NOT applied" and "nothing was elaborated" statements describe that moment.

**Summary.** Two committed spec fixtures were never elaborated by `lake build Autoform`, `lake build Autoform.CI` or `leanchecker --fresh` because no umbrella imported them. The audit found no clashes, no `sorry`/`axiom`, and recommended importing both next to `DoWhileSpec` and leaving the test-only `TestFixturePython` out.

```mermaid
flowchart LR
  subgraph W["Wired (applied)"]
    A["Autoform.lean<br/>import after DoWhileSpec (line 76)"]
    B["Autoform/CI.lean<br/>import after DoWhileSpec (line 28)"]
  end
  A --> S["Autoform.Specs.CharLiteralSpec<br/>Autoform.Specs.VariadicSpec"]
  B --> S
  S --> I["Autoform.Lang.Core.Semantics<br/>(already reached)"]
  T["Autoform.NLModel.TestFixturePython"] -. "NOT wired: test-only,<br/>built on demand" .-> I
```

## (a) Findings

### Reachability today

`grep -rn "CharLiteralSpec\|VariadicSpec"` over the tree (excluding .git, .lake) finds the two modules only in their own files plus one prose mention in `Autoform/Specs/CharLiteralSpec.lean:29`. Neither is imported by `Autoform.lean` or `Autoform/CI.lean`. Both were added in one commit, `cce9e80 Add CharLiteralSpec and VariadicSpec fixtures`, and are tracked (`git ls-files Autoform/Specs`). So their `#guard_msgs` checks and theorems are never elaborated by `lake build Autoform`, `lake build Autoform.CI`, or `leanchecker --fresh` (which replays only what is reachable; `Autoform.lean:21-28`): the gap the header of `Autoform.lean` describes.

Closest precedent: `Autoform/Specs/DoWhileSpec.lean` (same shape: one Core fixture, `#guard_msgs`, a `rfl` theorem), imported at `Autoform.lean:76` and `Autoform/CI.lean:28`; CharLiteralSpec cites it as its model (`CharLiteralSpec.lean:29`).

### Per-file audit

| Check | CharLiteralSpec | VariadicSpec | TestFixturePython |
|---|---|---|---|
| Tracked in git | yes | yes | yes (`.gitignore:137-138` ignores `Autoform/NLModel/*.lean` except this file) |
| Imports | `Autoform.Lang.Core.Semantics` (`:1`) | same (`:1`) | same (`:1`) |
| Import resolves | `Autoform/Lang/Core/Semantics.lean` exists; DoWhileSpec imports the same module (`DoWhileSpec.lean:1`) | same | same |
| Namespace | `Autoform.CharLiteralSpec` (`:35`, `:94`) | `Autoform.VariadicSpec` (`:31`, `:76`) | `Autoform.NLModel.TestFixturePython` (`:14`, `:33`) |
| Namespace collision | none: no other file contains the string | none | none: only tests refer to it (`tests/test_nl_refine.py:28`) |
| Theorem names | `asNumber_matches_cc`, `asNumber_differs_from_asString`; `grep -rn "theorem asNumber" Autoform` finds no other | `marker_turns_a_refusal_into_an_answer`; no other | none |
| `sorry` / `native_decide` / `axiom` | none as code; `grep` hits only doc text at `CharLiteralSpec.lean:31-32` ("unlike `native_decide` it introduces no axiom") | none | none |
| Generated modules referenced | none (all names from `Autoform.Core`) | none | none imported; `Autoform.Generated.PipelinePython` only in a docstring (`:9`), a per-run product, not tracked |
| `private def` names (`C`, `run`, `body`, ...) | file-private and namespaced, so cannot clash with `DoWhileSpec`'s `C`/`run` (`DoWhileSpec.lean:30,52`) | same | n/a (public `add`, `quotient`, `call` under their own namespace) |

Generated-module check: `Autoform/Generated/` tracks CMath, Cachetools, LinuxLibSample, SC, V8BaseSample (`git ls-files Autoform/Generated`). None of the three files depends on any of them, so untracked or gitignored generated output does not affect them.

### API used, checked against the sources (by reading, not elaboration)

| Item | Source |
|---|---|
| `Ctx` has `dialect`, `table`, `globals`, other fields defaulted; the literal `{ dialect := .cLike, table := [], globals := 0 }` is identical to `DoWhileSpec.lean:30` | `Autoform/Lang/Core/Semantics.lean:1029-1050` |
| `applyFunc ctx fuel heap fn self? vs kws : Heap x EResult`, so `(applyFunc C n [] f none vs []).2` is well typed (same shape as `DoWhileSpec.lean:52`) | `Semantics.lean:3449` |
| `Func` fields `name`, `params`, `body`, `vararg` | `Syntax.lean:790-795` |
| `Stmt` constructors `skip assign seq ifte loop ret` | `Syntax.lean:633-674` |
| `Expr.strByte : Expr -> Expr -> Expr` | `Syntax.lean:601` |
| `Lit.int`/`Lit.str` | `Syntax.lean:427-428` |
| `Val.tuple`, `Val.int`, `Val.str` | `Syntax.lean:213-226` |
| `EResult.val/exn/hole` | `Syntax.lean:1378-1382` |

VariadicSpec's claims match the semantics as written: with `vararg = some a`, `bindParams` sets `a` to `.tuple (vs.drop ps.length)` (`Semantics.lean:1504-1508`); with no vararg, `posRejected` is true when there are more arguments than parameters (`Semantics.lean:1531-1532`), which `applyFunc` turns into `.exn (.str "TypeError")` (`Semantics.lean:3453-3454`). Both fixture results follow, but whether the evaluator prints exactly the `#guard_msgs` strings was NOT verified (see risks).

TestFixturePython is deliberately not in the build: `tests/test_nl_refine.py:355` says "test-only, not imported by Autoform.lean"; it is built on demand with `lake build Autoform.NLModel.TestFixturePython` (`:358`); `docs/architecture.md:268` documents `NLModel/*.lean` as per-run products; `Autoform.lean:21-23` says the same of `Autoform/NL/NL<Module>.lean`. `lakefile.toml` has a single `lean_lib Autoform` with default globs, so the module is buildable by name without being imported.

### Other places that may need a matching edit

- `.github/workflows/ci.yml` "Proof inventory" step (about `:357-412`) keeps per-module theorem floors but none for `Specs/DoWhileSpec`, so none is required here. Optionally add floors (CharLiteralSpec 2, VariadicSpec 1) later; not part of this patch.
- `docs/integrity.md` is referenced from `Autoform.lean`'s trailing comment as the place listing what is in the replay graph. Not read here; check whether it enumerates Specs modules.

### Recommendation

1. Wire CharLiteralSpec and VariadicSpec into both `Autoform.lean` and `Autoform/CI.lean`, next to `DoWhileSpec`. They import only `Autoform.Lang.Core.Semantics`, which both umbrellas already reach, and contain no heavy `rfl` over a corpus (7 small `#eval`s and 3 theorems over 4000/200 fuel). They are not V8Base-sized, so the "keep the two lists in step" rule in `Autoform/CI.lean`'s docstring applies: both files.
2. Do NOT wire TestFixturePython: test-only by design, exercised on demand by the Lean-gated test, and importing it would put an NL-model namespace into every build. (If the owner disagrees, the one-line optional hunk is below, marked as such.)

## (b) Ready-to-apply diff

Apply from the repo root with `git apply docs/wiring-patch.diff` after extracting the block below, or by hand. Context lines are exact copies of the current files.

```diff
--- a/Autoform.lean
+++ b/Autoform.lean
@@ -73,7 +73,9 @@
 -- 73/73 in about ten minutes.
 import Autoform.SpecsGen.V8Base
 import Autoform.Specs.DoWhileSpec
+import Autoform.Specs.CharLiteralSpec
+import Autoform.Specs.VariadicSpec
 
 -- The split V8Base specification modules are imported above and participate in
 -- both the build and fresh replay. Generated.SC and the experimental V8Exp/V8Exp2
--- a/Autoform/CI.lean
+++ b/Autoform/CI.lean
@@ -26,6 +26,8 @@
 import Autoform.SpecsGen.V8BaseSample
 import Autoform.SpecsGen.LinuxLib
 import Autoform.SpecsGen.LinuxLibSample
 import Autoform.Specs.CppCastSpec
 import Autoform.Specs.DoWhileSpec
+import Autoform.Specs.CharLiteralSpec
+import Autoform.Specs.VariadicSpec
 import Autoform.SpecsGen.CommonsLang3
 
 /-!
```

Hunk line numbers are approximate; use `git apply --recount` or patch by context. The `Autoform.lean` hunk anchors on `import Autoform.Specs.DoWhileSpec` (currently line 76), the `CI.lean` hunk on the same import (currently line 28).

Optional, NOT recommended (TestFixturePython): to force it into the build, add `import Autoform.NLModel.TestFixturePython` after the new imports in both files.

## (c) Risks (Lean cannot be run here)

| # | Risk | Detail |
|---|---|---|
| 1 | Nothing was elaborated | The specs may fail `lake build` for reasons invisible to reading; wiring them would turn `lake build Autoform.CI` red, and the V8Base-excluded CI job and `leanchecker --fresh` with it. Before merging, run `lake build Autoform.Specs.CharLiteralSpec Autoform.Specs.VariadicSpec` on a machine with Lean. |
| 2 | `#guard_msgs` exact strings | `CharLiteralSpec.lean:68-79` expect `Autoform.Core.EResult.val (Autoform.Core.Val.int 3)`; `VariadicSpec.lean:56-61` expect `...Val.tuple [Autoform.Core.Val.int 1, Autoform.Core.Val.int 2]` and `EResult.exn (Autoform.Core.Val.str "TypeError")`. Derived `Repr` formatting (wrapping at width 120, parenthesisation) not checked; a one-character mismatch fails the build. The long VariadicSpec line (`:56`) is the most likely to wrap. |
| 3 | `rfl` theorems | `CharLiteralSpec.lean:82-93`, `VariadicSpec.lean:66-69` rely on kernel reduction of `applyFunc` through `strByte`, `binop "=="`, `loop` and `bindParams`. `applyFunc` is structural recursion on fuel and the comment at `Semantics.lean:1021-1022` shows proofs about it are sensitive to unfolding. If any step is well-founded recursion or irreducible, `rfl` fails; fix is `by decide` or `by simp [...]`; untested which. Fuel 4000 on a 9-iteration loop is also an untested kernel cost. |
| 4 | `==` on `.int` vs `.str` | The claim in `CharLiteralSpec.lean` that `asString` returns 0 for every input depends on `==` between `.int` and `.str` evaluating to false, not a hole or exception, under `.cLike`. Not verified; a hole would fail the `#guard_msgs` and `asNumber_differs_from_asString`. |
| 5 | Import order, memory | The new modules need only `Autoform.Lang.Core.Semantics`, imported earlier in both files, so order should not matter. Memory/time impact should be small but is unmeasured; `CI.lean`'s docstring says the CI runner is memory constrained. |
| 6 | Proof-inventory floors | `ci.yml` (about `:357-412`) does not mention these modules, so a later deletion of their theorems would not be caught by text count; `lake build` catches a failing proof but not a removed one. |
| 7 | Allowlists | Not done and not verified: whether `docs/integrity.md` or `scripts/check_wiring.py` (task T2, in another worktree) has an allowlist needing an update once these are imported. |
