# Findings the tooling produced

Each item was found by the tooling, not designed in. Moved from the top-level README on 2026-12-15; nothing was removed.

## The oracle

Each item below was found by the tooling, not designed in. On its first run the
differential harness found a bug:

```
DIVERGENCE fmod(6, -9): cpython=-3 lean=6
DIVERGENCE gcdish(16, -20): cpython=-4 lean=4
```

Python floors integer division and modulo; C and Java truncate toward zero. The
semantics had assumed one convention. The fix was not to patch an operator but to make
the semantics **dialect-parameterized** (`Core.Dialect`), with the transpiler recording
the source language. Mislabelling C as Python reproduces 7 divergences, so the harness
discriminates.

This is the failure mode `STRATEGY.md` §5 describes — a proof about a semantics that does
not match the runtime — caught automatically rather than by inspection.

## Findings the tooling produced (not designed in)

- **Dialect arithmetic.** The differential harness caught Python's floored `%` against
  Lean's `Int`, which had mistranslated every C and Java program. Fix: the Core language
  is now parameterized by dialect.
- **Vacuity the dependency check cannot see.** The mutation gate scored `evalStmt_sound`
  at 25% (WEAK) — every survivor was an `evalBExpr` mutation, because `BigStep`'s side
  conditions are stated in terms of `evalBExpr` itself, so a mutation changes both sides
  of the equation. Characterization lemmas were added to fix that, and a 100% score was
  reported; that figure was never attributable, because `scripts/mutate.py`'s
  `error_lines` regex did not match this toolchain's diagnostics. Both the regex and the
  coarse "credit every theorem" fallback are now gone, and the gate has been **re-run
  over all 39 mutants of `Autoform/Lang/Imp/*`** with attribution working
  (`mutation-Imp.json`, 0 coarse / 0 inconclusive):
  **24 of 27 scored mutants are killed by some theorem.** The 3 survivors are `_+1` →
  `_+0` on the fuel patterns, which are equivalent mutants — `| 0, _, _` is the first
  arm, so they are unkillable by construction. Two things the re-run found that the
  100% had hidden: `evalExpr` was characterized by nothing at all, so `+`→`-`, `-`→`+`
  and `*`→`/` survived every theorem in the file; and a hole reached under a loop could
  be reclassified as `outOfFuel` with no theorem objecting — the *"Ignorance ≠
  behaviour"* distinction two lines up. Both are now pinned. No single theorem scores
  above 26%: the useful quantity is the union, not a per-theorem percentage.
- **41% of the FVSpec benchmark is vacuous under static screening.** 3,833 of 9,352
  analyzed problems. The dominant pattern: Python determinism tests (`f(x) == f(x)`)
  transliterated into Lean, where purity makes them `rfl`. Spec *translation* is not spec
  *preservation*.
- **Short-circuit evaluation returned a wrong answer.** `safemod(-11, 0)` returned `0` in
  CPython and raised `ZeroDivisionError` in Lean, because `b != 0 and a % b == 0` divided
  anyway. It had been conservative until exceptions were added — fidelity work makes other
  fidelity bugs findable, so the gaps are not independent.
- **A stale `.olean` made the oracle lie.** It answered with the previous semantics and
  produced 10 fictitious divergences before being caught. An oracle reading a stale cache
  is worse than no oracle: it is specifically wrong. Oracles must now establish they are
  reading the current artifact before reporting.
- **`<operator>.and`/`.or` are bitwise, not logical.** They had been mapped to `&&`/`||`,
  computing wrong answers. Now holes.
- **Static hole-freedom does not imply the program runs.** An untranslated callee is
  invisible in the AST, so the ledger reports hole-free, call-closed, and dynamic-hole
  risk as three separate numbers.
- **A Python trap named itself in prose.** `1 << -1` raised `.exn (.str "negative
  shift count")` where CPython raises `ValueError`, so `except ValueError:` could not
  catch it. `Numeric.lean`'s own dialect table had said `ValueError` all along; nothing
  compared the table to the code. Fixed, and `python_shiftCount_trap` keeps it fixed.
- **A `@property` read computed `unit`, silently, in the tracked corpus.** `c.currsize`
  calls a getter; the exporter lowered it to a field read; the field is name-mangled, so
  it does not exist; `evalExpr` answered `unit` with no hole. CPython says `1`. The read
  now holes, which *raised* the hole count by 18 — a metric that falls when a silent wrong
  answer is corrected is measuring the wrong thing (STRATEGY.md §57.6).
- **Re-exporting the stale corpus would have cost 86 functions.** 26 holes committed,
  134 in a fresh export, none of them bugs — the exporter had learned to refuse what it
  cannot model. The remedy everyone reaches for was measured and not applied
  ([integrity](integrity.md)).
- **`nonlocal` was filed under "needs new semantics"; Core already expressed it.**
  Capturing a `Val.ref` by value shares the object behind it, which is a closure cell.
  The blocker was in the exporter, and the fix reused the boxing machinery built for C
  address-taken locals (STRATEGY.md §57.7).
- **163 became 3.** The container switchover broke 163 declarations across 34 files and
  was nearly abandoned as needing a corpus nobody has. 33 of the files were a `.cLike`
  corpus, only Python boxes, and one dialect gate removed them all. Same measurement,
  wrong inference, caught (STRATEGY.md §57.8).
- **The switchover left the oracle byte-identical.** Boxing every list and dict literal
  moved not one compared case on `cachetools`, because its inconclusive cases are
  unmodelled builtins, not containers. A capability can be verified against the runtime
  and leave every headline exactly where it was.
- **Cheaper to write is not cheaper to prove.** Property dispatch by a name marker needs
  no new `Ctx` field, and its side condition needs a proof that a name is *absent* from a
  209-entry table — which neither `rfl` nor `simp` can do. The `Ctx` field that cost 289
  declarations makes absence `[] = []`. Which design is cheap is not visible until the
  proof is attempted (STRATEGY.md §57.10).
