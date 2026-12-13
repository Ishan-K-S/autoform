# Fuel, termination, and proofs at a fixed budget

The Core interpreter is **fuel-indexed**: every evaluation function takes a `Nat` budget that strictly decreases on each recursive call, so it is total and Lean accepts it without `partial`. Every result therefore has a third possibility besides "a value" and "an exception": the budget ran out. A spec proved at one budget is lifted to every larger one by a fuel-monotonicity theorem (`Autoform/FuelMono.lean`) plus a guard showing the recorded run did not run out.

```mermaid
flowchart LR
  A["spec proved at FUEL"] --> G{"guard: run did<br/>not outOfFuel?"}
  M["applyFunc_fuel_mono_all<br/>(FuelMono.lean)"] --> T
  G -->|"yes"| T["all_transfer<br/>(SpecsGen/Basis.lean)"]
  T --> F["forall fuel, FUEL <= fuel<br/>law holds"]
  G -->|"no"| X["not transportable"]
```

```lean
inductive EResult where
  | val      : Val → EResult
  | exn      : Val → EResult
  | hole     : String → EResult
  | outOfFuel : EResult
```

| outcome | meaning |
|---|---|
| `val` / `exn` | the program did this |
| `hole l` | the program contains a construct we did not translate — *ignorance*, counted in the ledger; a permanent gap in the semantics |
| `outOfFuel` | we did not look far enough — also ignorance, but ours, not the transpiler's; a budget we chose |

`hole` and `outOfFuel` are kept apart: collapsing them would let "we did not look" be reported as "the code is untranslated", or the reverse.

## What fuel is not

- Not a termination argument. `outOfFuel` does not mean the program diverges, and a program that terminates in CPython can still exhaust any budget.
- It bounds execution of the formal model. It does not prove source-to-model fidelity or that the returned value meets an independent specification.
- Total correctness (this function terminates on this domain) needs a decreasing measure, which `execStmt_loop_rule` in `Autoform/Refine.lean` takes as an explicit argument.

## The resulting problem

A spec proved at one budget states what the model computes with that budget. Transporting it to every larger budget needs a monotonicity theorem and evidence that the recorded execution did not run out of fuel. Since the laws are `Bool`-valued and `outOfFuel` is a distinct constructor, a law could in principle hold at `FUEL` for the wrong reason.

## Fuel monotonicity

`Autoform/FuelMono.lean` closes the obligation. For each of the eight mutually recursive interpreter functions (the `mutual` block of `Semantics.lean`; `FuelMono.lean` calls it "the eight-way simultaneous statement"):

> raising the budget cannot change a result that did not run out of fuel.

```lean
theorem applyFunc_fuel_mono_all {ctx} {k k'} … (hk : k ≤ k')
    (he : applyFunc ctx k h ρ … = (h', r)) (hne : r ≠ .outOfFuel) :
    applyFunc ctx k' h ρ … = (h', r)
```

```mermaid
flowchart TD
  I["one induction on fuel<br/>8-way conjunction"] --> S["_fuel_succ_all<br/>k to k+1"]
  S --> C["_fuel_mono_all<br/>k <= k'"]
  I --- E["evalExpr, evalList, evalPairs, execStmt"]
  I --- E2["execFor, execForRef, applyFunc, applyClosure"]
```

- Every recursive call is at `k`, so one induction hypothesis serves all eight. `execForRef` is the boxed-container iteration case that re-reads the container each step.
- Each function has a `_fuel_succ_all` form (`k` to `k+1`) and a `_fuel_mono_all` corollary (`k ≤ k'`).
- The out-of-fuel spelling differs per function and is documented at each:

| functions | out-of-fuel form |
|---|---|
| `evalExpr` / `applyFunc` / `applyClosure` | `EResult.outOfFuel` |
| `evalList` / `evalPairs` | `Sum.inl .outOfFuel` |
| `execStmt` / `execFor` / `execForRef` | a `Ctl` constructor |

Axiom basis: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`.

## Finalizers and incomplete execution

```mermaid
flowchart TD
  B["body exits: return / exn /<br/>break / continue + locals"] --> K{"body fully<br/>interpreted?"}
  K -->|"no: hole or outOfFuel"| N["finalizer NOT run;<br/>incomplete result kept"]
  K -->|"yes"| Z["run finalizer"]
  Z --> Q{"finalizer exit"}
  Q -->|"normal"| P["updated locals + pending exit;<br/>value/payload preserved"]
  Q -->|"abnormal"| R["new exit replaces pending one"]
```

- A language-level return, exception, break or continue carries the local environment at its exit point; handlers and finalizers use it.
- Holes and exhausted fuel mean the body was not fully interpreted, so its finalizer is not run. A `finally: return 1` cannot erase a translation gap or turn an unfinished loop into an apparent result.
- Regression theorem `tryFinally_preserves_incomplete`: an insufficient budget reports `outOfFuel` instead of the partial value previously returned by the finalizer; with sufficient fuel it returns the complete result. This correction lets the unrestricted monotonicity proof cover every statement constructor; `fuelMonoExclusions` is now `[]`.
- Legacy predicates `tfFreeS` and `TFFreeCtx` still mean a statement or context contains no finalizer. Older theorem entry points accept these premises for existing generated modules; new `_all` entry points do not require them. Historical generated comments describing a finalizer counterexample refer to the previous semantics.

## Discharging the obligations

With monotonicity, every `…_at_FUEL` theorem lifts to its ∀-fuel form:

```lean
theorem X : ∀ fuel, FUEL ≤ fuel → ((dom_X).all (lawY C fuel f_…)) = true
```

The route, in `Autoform/SpecsGen/Basis.lean`: `runCase_fuel_mono_all` reduces a `Case` to `applyFunc_fuel_mono_all`; `all_transfer` lifts a per-element guard-and-law implication over the domain list. The per-law `_fuel_mono_all` lemmas include finalizers, and the generator uses these unrestricted entry points.

The guard is the transport's only side condition: nothing is assumed about the context, the table, or any body the run does or does not reach (`FuelMono.lean`, "Reachability form of the side condition", `applyFunc_fuel_mono_of_defined`). How it is discharged depends on the family:

| family | discharge |
|---|---|
| `conform_*` (and `charact_*`) | the recorded outcome is a value or an exception and the law says the interpreter reproduced it, so the run completed. `lawConform_defined` turns the law into the guard; the generated proof checks `defined o.expected` on the recorded literal and evaluates each case **once** in the kernel |
| every other family | the `g…` guard is evaluated over the law's own domain, because no outside observation says what the result was, and `lawCommutes` in particular is satisfied by two `outOfFuel` results |

**Where kernel time goes** is not the transport. Measured on Click (2026-10-10): a call to a bare builtin name misses `Ctx.resolve`'s exact lookup and scans every table key by suffix; each `String.toList` in that scan decoded a UTF-8 key through well-founded recursion, about 40 MB and 150 ms of kernel work per key -- 24 GB over the Click table, which is why 30 conformance theorems across Requests, Click and Jinja2 were over the 16 GB proof budget. `strEndsWith`/`strStartsWith`/`stripSig` now compare byte lists (`Semantics.lean`, with the agreement proofs), which never decode.

Run `./assure.sh examples/python_control ControlFlow` to regenerate native comparisons, conformance proofs, mutation checks and independent replay for the control-flow examples. Current proved and open counts are recorded in its reports.

## Vacuity in `lawCommutes`

`EResult.beq r₁ r₂` is `true` when both sides are `outOfFuel`, so a commutation law could hold vacuously, with both orders equally failing to compute. The guard `gComm` checks both argument orders and is evaluated over each law's own domain before emission, for all 83 live laws.

Result: 0 cases reached `outOfFuel` at `FUEL`. It never mattered on this corpus. The guard stays on the emission path, because "it does not happen to bite here" and "it cannot bite" are different claims.

## Regenerating

```bash
lake build Autoform.FuelMono           # the monotonicity theorems
lake env lean Autoform/FuelMono.lean   # re-elaborate from source, print axioms
scripts/synth_specs.py <Module> …      # re-derive the specs and their fuel forms
```

Re-derive any figure here before relying on it: a stale `.olean` produced ten fictitious divergences on this project once already (`STRATEGY.md` §19).
