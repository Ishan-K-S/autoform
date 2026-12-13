# Conformance coverage analysis (cachetools)

Scope: classify the INCONCLUSIVE conformance cases for `cachetools`, rank the causes, and say which fixes are Python-side (`scripts/differential.py`) and which need exporter (Scala/Joern) or Core semantics (Lean) work. No code was changed. Nothing was re-measured: Lean, Joern and lake are not installed on the analysis machine, so every number is read from a checked-in artifact or from source, with file:line.

**Summary.** The README's 94 / 0 / 133-on-227 figure cannot be reproduced from the tree, so the ranking uses the closest checked-in run (the defect corpus). There, all 40 inconclusive cases are Core `hole`s, not Python-harness verdicts. The top two causes (`with <lock>:` and non-callable callees) are 50% of them. The larger limit is coverage: about 8% of hole-free functions are compared.

```mermaid
flowchart TD
  C["Case run through Lean Core"] --> V{"Core answer"}
  V -->|"agree / diverge"| K["conclusive"]
  V -->|"hole or outOfFuel"| H["INCONCLUSIVE<br/>differential.py:5348-5352"]
  H --> E["Exporter / Core / stdlib contract<br/>(all 40 checked-in cases)"]
  C -.->|"encoder refusal before the case runs"| S["skip, NOT counted INCONCLUSIVE<br/>(differential.py:469-512)"]
```

## 1. The README figure is not reproducible from the tree

README.md:138 states `conformance.json`: **94 agree, 0 divergences, 133 INCONCLUSIVE** on 227 cases (re-landed 2026-10-09). docs/integrity.md:271-274 repeats it ("every inconclusive a named gap") with no per-cause breakdown.

| Finding | Detail |
|---|---|
| Artifact absent | `conformance.json` is gitignored (`.gitignore:22`) and absent. `git log --all -- conformance.json` shows only commits 4e56c11 and 1c30a7e; neither blob parses (`json.load`: "Expecting value line 1 column 1"). `ledger-Cachetools.json` is likewise gitignored (`.gitignore:23`) and absent. |
| Not bound | `scripts/check_docs.py` does not bind 94 / 133 / 227: its only mention of `conformance.json` is a comment (`scripts/check_docs.py:60`). README.md:131-132 says check_docs reads these figures from the artifacts; for the cachetools conformance row that is not true in the tree (the Java row is bound, to `evidence-CommonsLang3.json`, `check_docs.py:67-76`). |
| Defect-corpus runs | Only checked-in cachetools `conformance.json` files: `artifacts/defect/DefectCachetools/{same,cross}-revision/conformance.json` (plus `.log`). Different population: module `DefectCachetools`, 499 functions (AST includes `tests/*.py`, `extensions {".py": 498}`), 416 hole-free, 600-case cap, 100 cases per function, `--no-cache`; 560 and 564 conclusive cases, not 227. They do not reproduce the README figure and must not be quoted as it (`docs/evidence-cachetools.md:10-12`). |
| Log-only run | `artifacts/defect/DefectCachetoolsNeg/*/conformance.log` (cachetools 7.1.4 / 7.1.5, 493 functions): no json. |
| Missing | No `core-oracle-Cachetools*.json`, `evidence-Cachetools*.json` or `ledger-Cachetools.json`. `mutation-Cachetools.json` and `mutation-SpecsGenCachetools.json` are irrelevant to conformance (README.md:140 already says the latter is `BASELINE_FAILED`). |
| Checkable statically | `ast-Cachetools.json` (209 functions) has exactly 5 static holes in 5 functions: 4 x `class-construction:unresolved-lexical-identity:OrderedDict`, 1 x `...:WeakKeyDictionary`. Matches "204 of 209 hole-free" (README.md:139, docs/integrity.md:277-279). The ledger is not in the tree, so the 150 verifiable-core figure is unchecked. |

Conclusion: the 133 INCONCLUSIVE cases cannot be classified from the tree. The analysis uses the defect-corpus runs; how the 227-case run would classify is unknown.

## 2. Ranked causes in the checked-in artifacts

Source: `inconclusive_detail` in each `conformance.json` (key `"<function>: <label>"`, value = case count). The label is the Lean hole label (`lr[1]` of a `hole` answer) or an adjudication label, produced at `scripts/differential.py:5330-5398` and tallied at `:5428-5431`. Counts are summed by the label after the colon; sums equal the artifacts' `inconclusive` field (40 and 36).

Same-revision run (`artifacts/defect/DefectCachetools/same-revision/conformance.json`: 560 agree, 0 diverge, 40 INCONCLUSIVE, 600 kept cases):

| rank | cause (label) | cases | share of incon | functions |
|---|---|---|---|---|
| 1 | `field:__enter__:non-object` | 13 | 32.5% | `_condition(_info).cache_clear/cache_info`, `_locked(_info).cache_clear/cache_info` |
| 2 | `call:value:not-callable` | 7 | 17.5% | `RRCache.popitem`, `RRCache.__delitem__`, `_unlocked_info.cache_info`, `CountedCondition.wait_for` |
| 3 | `field:inf:non-object` | 5 | 12.5% | `tests/test_tlru.py default_ttu` |
| 3 | `call:super` | 5 | 12.5% | `Cached.__init__` (tests), `CountedCondition.__init__` (tests) |
| 5 | `class-attribute:nested-class` | 3 | 7.5% | `TTLCache._Link.__reduce__` |
| 5 | `mcall:<absent:external>warnings.warn:not-a-class-method` | 3 | 7.5% | `_warn_classmethod`, `_warn_instance_dict` |
| 7 | `call:type` | 1 | 2.5% | `Cache.__repr__` |
| 7 | `setField:v:non-object` | 1 | 2.5% | `_uncached_info.cache_clear` |
| 7 | `binop:<` | 1 | 2.5% | `Cache.setdefault` |
| 7 | `class-definition:decorator-or-metaclass` | 1 | 2.5% | `TLRUCache._Item.__lt__` |
| | total | 40 | 100% | |

Cross-revision run (`.../cross-revision/conformance.json`: 563 agree, 1 diverge, 36 INCONCLUSIVE; sum 36): `field:__enter__:non-object` 13; `call:value:not-callable` 8; `mcall:...warnings.warn:not-a-class-method` 4; `class-definition:decorator-or-metaclass` 3; `field:inf:non-object` 3; `binop:<` 2; `call:type` 1; `call:super` 1; `setField:v:non-object` 1. The top two rank identically across runs. The one divergence (`Cache.__setitem__(4, 7)`) is the injected defect, not an inconclusive; out of scope.

By origin (`by_origin`), inconclusive / cases:

| run | suite-traced | constructed | random |
|---|---|---|---|
| same-revision | 1 of 528 | 31 of 64 | 8 of 8 |
| cross-revision | 1 of 523 | 28 of 68 | 7 of 9 |

So 39 of 40 (same) and 35 of 36 (cross) come from cases the oracle synthesised, not from the test suite's own calls.

### The bigger limit is coverage, not INCONCLUSIVE

- Both defect runs compare 7.3-8.2% of hole-free functions (`coverage.compared_fraction_of_hole_free` 0.0817 same, 0.0793 cross; `compared` 34 and 33 of 499).
- `coverage.status_counts` (same): compared 34, blocked (unexercised) 343, not-translated-fully (holes) 83, blocked (semantics/transpiler) 19, blocked (value model) 20.
- Skips, in call events (`conformance.json` `skipped`): `skip_unencodable_args` 4179, `skip_unencodable_ret` 2723, `skip_no_instance` 245.
- The case cap (`MAX_TOTAL_CASES`, default 600, `differential.py:176`) dropped 4228 of 4828 recorded cases (`case_cap`).
- Within unencodable skips (`unencodable_reasons`): `Cache.__getitem__: wide` 4000; the rest dominated by `local-class-captures` (168 summed) and `class-identity-unresolved:...dict_keyiterator` 23. These are Python-side encoder refusals (`differential.py:469` `local-class-captures`, `:499/:511` `container-subclass-state`, `:506/:512` `wide` with `MAX_ELEMS = 512` at `:183`), not counted as INCONCLUSIVE, so that share understates what is unexamined.
- A "much smaller inconclusive share" is cheap to get by shrinking the population, which is not an improvement; the honest metric is compared functions and conclusive cases.

## 3. Cause by cause: where the verdict comes from and who can fix it

Common path: the generated Lean harness runs the case through Core; `hole` or `outOfFuel` becomes `{"kind": "incon", "label": lr[1]}` (`scripts/differential.py:5348-5352`). Python-harness labels, none of which occurs in the checked-in artifacts:

| label | site |
|---|---|
| `lean-no-answer` | missing interpreter answer (`:5336-5338`) |
| chunk label | chunk timeout (`:5421-5422`) |
| `representation:value-vs-object` | value-vs-object clash (`:5354-5362`) |
| unmodelled exception payload | `:5369-5376` |
| `heap-comparison-budget-or-no-answer` | heap-graph budget miss (`:5386-5393`) |

Every checked-in inconclusive is a Core `hole`: Core semantics or the exporter, not the Python harness, produces the verdicts.

| cause | hole producer | owner | Python-side fix possible? |
|---|---|---|---|
| `field:__enter__:non-object` | `Semantics.lean:2961`, `:2965`, `:2969` (field read on a non-object). The exporter lowers `with cm:` to `manager.__enter__` then call (`SourceCompiler.scala:7925-7935`); the receiver is a lock/condition passed in by the case | Core + exporter | Partly. Which of the three branches fires is not verifiable here (no Lean run). If the case builder passes a lock as an opaque/non-object, the encoder could supply a modelled context-manager object. Robust fix: a Core contract for `threading.Lock/RLock/Condition` enter/exit (as the external-base contracts, docs/contracts.md) |
| `call:value:not-callable` | `Semantics.lean:3142-3143`, `:3178-3179` (callee is neither `fn` nor `clos` nor boxed fn) | Core, possibly harness | Unclear. For `RRCache.popitem` the callee is likely a `choice` argument or attribute the encoder passes as data. Python-side: encode callables as `Val.fn`/closures. Not verified which values reach this hole |
| `field:inf:non-object` | `Semantics.lean:2961-2969`; `inf` read off a module-like value (`math.inf`) | Core (Stdlib) | No. Needs a modelled `math.inf`; floats are a value-model gap (`differential.py:5583-5587` "floats, sets, opaque C objects") |
| `call:super` | `Semantics.lean:3099` (`call:{f}` after `Stdlib.builtin` and `Iteration.builtin` both return none); `super` unmodelled (`Stdlib.lean:2425`, `:2469`) | Core | No. Needs `super()` semantics. Both hits are in test-defined classes (`tests/`); a population filter could exclude them but that hides rather than fixes |
| `class-attribute:nested-class` | exporter emits an opaque class attribute for a nested `class` (`SourceCompiler.scala:879`) | Exporter | No |
| `class-definition:decorator-or-metaclass` | exporter barrier for any decorated class (`SourceCompiler.scala:839-840`); here `functools.total_ordering`, see `Autoform/Specs/CachetoolsSpec/Part3.lean:53-62` | Exporter + Core contract | No. Part3.lean:60-62 names the fix (a `total_ordering` contract) |
| `mcall:...warnings.warn:not-a-class-method` | `Semantics.lean:3283`; `warnings` is an external module with no model | Core stdlib | No. Contract `warnings.warn` as an effect-free call |
| `call:type`, `binop:<`, `setField:v:non-object` | `Semantics.lean:3099` (`type` unmodelled builtin), `:206`/`:472` (`binop` on unsupported operand pair), `:3659-3660` | Core | No. One case each |

Older evidence for the 7.1.6 defect model (docs/evidence-cachetools.md:107-125, a prior run with 165/160 inconclusive of 600) shows a different dominant cause: `class-attribute:unmodeled-value` (91 `Cache.__setitem__` cases, `_DefaultSize`) and `class-attribute:external-base:...MutableMapping:popitem` (6). The checked-in json of the same runs no longer contains those labels (the table at evidence-cachetools.md:16-18 matches the json, the one at :107-111 does not), so they are historical and not counted above. The doc itself (evidence-cachetools.md:140-143) says modelling `_DefaultSize` is "a transpiler/semantics change, not an oracle change".

## 4. Fix proposals for the top causes

| # | Cause | Share | Proposal | Expected effect |
|---|---|---|---|---|
| 1 | `with <lock>:` (`field:__enter__:non-object`) | 13 of 40 = 32.5%; 13 of 36 = 36.1% | Core contract for the context-manager protocol of `threading.Lock`/`RLock`/`Condition` (enter returns the receiver or true, exit returns false, no state change); case builder in `differential.py` encodes a lock argument as that contract object. Step 1, diagnostic and Python-side: run one case with `lean_repr` printed (`adjudicate` stores `"lean_repr": line[:400]` for agree/diverge and `undecidable` verdicts, `:5395-5398`, but the `hole`/`outOfFuel` return at `:5348-5352` carries only the label; add `lean_repr` there). | If all 13 flip: 13 cases, about 33% |
| 2 | Non-callable callee (`call:value:not-callable`) | 7 of 40 = 17.5%; 8 of 36 = 22.2% | First record which value reaches `Semantics.lean:3142` (same diagnostic). If it is a callable the encoder passed as data (`RRCache.popitem(choice)`, `CountedCondition.wait_for(predicate)`), fix the case builder: encode Python callables as function values, or refuse them with `Unencodable` so they count as skips. Refusing is honest but only moves the case out of this tally; it adds no coverage. | |
| 3 | `math.inf` and `super()` | 10 of 40 = 25% | Core work (a modelled float infinity, a `super` builtin); not Python-side. All 5 and 5 hits are in `tests/`, so fixing them mostly helps test helpers, not library code. | |
| 4 | Remaining 7 cases | 17.5% | 1-3 cases per cause; exporter or stdlib-contract items; do not justify work before 1-3. | |

## 5. What "much smaller inconclusive share" requires

Same-revision: 40 of 600 is 6.7% of kept cases, already far below the README's 133 of 227 = 58.6%. The two are not comparable: the README ratio depends on 227 cases with no generation-cap pressure and a different AST (209 functions, suite-traced only).

| Lever | Effect |
|---|---|
| Fix causes 1 and 2 (20 of 40) | Halves the checked-in INCONCLUSIVE count; needs Core contract work (Lean), which cannot be built or tested on this machine. |
| Python-side only (diagnostic logging, encoding callables and locks, raising the cap with `AUTOFORM_CASE_CAP`, `MAX_ELEMS`) | Changes coverage and the shape of the tally, not what Core can decide. Cannot remove `call:super`, `math.inf`, `nested-class`, `decorator-or-metaclass`, or `warnings.warn` holes. |
| Compared coverage (the larger lever) | 33-34 of 416 hole-free functions (about 8%). 343 are "blocked (unexercised)"; 245 methods have "no instance reached by the test suite" (`skip_no_instance`, `differential.py:4687-4688`). Needs receivers: instances for subclasses (`container-subclass-state`, `local-class-captures`) and iterators (`class-identity-unresolved:dict_keyiterator`, 23 cases): Python-side encoder/snapshot work (`differential.py:469-512`), but each unlocked case may surface new Core holes. Unmeasured risk: the INCONCLUSIVE share can rise as coverage grows. |

State a target on both axes (for example conclusive cases and compared functions), not the INCONCLUSIVE percentage alone.

## 6. What could not be verified

- The 94 / 0 / 133 on 227 figure (no artifact).
- Which of the three `field:..:non-object` branches (`Semantics.lean:2961`, `:2965`, `:2969`) fires for `__enter__`, and which value reaches `call:value:not-callable`: no Lean here and the artifact stores no `lean_repr` for inconclusive cases.
- That causes in the 227-case run match the defect runs' ranking.
- The effect of any proposed fix; none was implemented.
