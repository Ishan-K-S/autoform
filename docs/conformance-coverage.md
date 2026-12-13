# Conformance coverage analysis (cachetools)

Scope: classify the INCONCLUSIVE conformance cases for `cachetools`, rank the causes,
and say which fixes are Python-side (`scripts/differential.py`) and which need exporter
(Scala/Joern) or Core semantics (Lean) work. No code was changed. Nothing here was
re-measured: Lean, Joern and lake are not installed on the analysis machine, so every
number below is read from a checked-in artifact or from source, with file:line.

## 1. The README figure is not reproducible from the tree

README.md:138 states `conformance.json`: **94 agree, 0 divergences, 133 INCONCLUSIVE** on
227 cases (re-landed 2026-10-09). docs/integrity.md:271-274 repeats it ("every
inconclusive a named gap") but gives no per-cause breakdown.

* `conformance.json` is gitignored (`.gitignore:22`) and absent from the worktree.
  `git log --all -- conformance.json` shows it was only ever touched in commits 4e56c11 and
  1c30a7e, and neither blob parses as JSON here (both fail `json.load`, "Expecting value
  line 1 column 1"). `ledger-Cachetools.json` is likewise gitignored (`.gitignore:23`) and
  absent.
* `scripts/check_docs.py` does not bind the 94 / 133 / 227 figures: its only mention of
  `conformance.json` is a comment (`scripts/check_docs.py:60`), and the figures 94 and 133
  do not appear in it. README.md:131-132 says check_docs reads these figures from the
  artifacts; for the cachetools conformance row that is not true in the tree (the Java row
  is bound, to `evidence-CommonsLang3.json`, `check_docs.py:67-76`).
* The only checked-in cachetools `conformance.json` files are
  `artifacts/defect/DefectCachetools/{same,cross}-revision/conformance.json` (plus
  `.log`). They measure a different population: module `DefectCachetools`, 499 functions
  (the AST includes `tests/*.py`, `extensions {".py": 498}`), 416 hole-free, a 600-case
  cap, 100 cases per function, `--no-cache`. They carry 560 and 564 conclusive cases, not
  227. They do not reproduce the README figure and must not be quoted as it.
  `docs/evidence-cachetools.md:10-12` describes them.
* `artifacts/defect/DefectCachetoolsNeg/*/conformance.log` (cachetools 7.1.4 / 7.1.5, 493
  functions) is a second cachetools-family run, log only (no json).
* No `core-oracle-Cachetools*.json`, `evidence-Cachetools*.json` or `ledger-Cachetools.json`
  exists. `mutation-Cachetools.json` and `mutation-SpecsGenCachetools.json` are mutation
  artifacts, irrelevant to conformance (README.md:140 already says the latter is
  `BASELINE_FAILED`).
* What can be checked statically: `ast-Cachetools.json` (209 functions) has exactly 5
  static holes in 5 functions: 4 x `class-construction:unresolved-lexical-identity:OrderedDict`
  and 1 x `...:WeakKeyDictionary`. That matches the "204 of 209 hole-free" claim
  (README.md:139) and docs/integrity.md:277-279. The ledger itself is not in the tree, so
  the 150 verifiable-core figure is unchecked.

Conclusion: the 133 INCONCLUSIVE cases cannot be classified from the tree. The analysis
below uses the closest checked-in evidence (the defect-corpus runs) and says so. Where the
classification would differ for the 227-case run, that is unknown.

## 2. Ranked causes in the checked-in artifacts

Source fields: `inconclusive_detail` in each `conformance.json` (key `"<function>: <label>"`,
value = case count). The label is the Lean hole label (`lr[1]` of a `hole` answer) or an
adjudication label, produced at `scripts/differential.py:5330-5398` and tallied at
`:5428-5431`. I summed counts by the label after the colon. The sums equal the artifacts'
`inconclusive` field (40 and 36).

Same-revision run (`artifacts/defect/DefectCachetools/same-revision/conformance.json`,
560 agree, 0 diverge, 40 INCONCLUSIVE, 600 kept cases):

| rank | cause (label) | cases | share of incon | functions it appears in |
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

Cross-revision run (`.../cross-revision/conformance.json`, 563 agree, 1 diverge, 36
INCONCLUSIVE): `field:__enter__:non-object` 13; `call:value:not-callable` 8;
`mcall:...warnings.warn:not-a-class-method` 4; `class-definition:decorator-or-metaclass` 3;
`field:inf:non-object` 3; `binop:<` 2; `call:type` 1; `call:super` 1; `setField:v:non-object`
1 (sum 36). The ranking of the top two is identical across runs.

By origin (`by_origin`): same-revision, suite-traced 1 inconclusive of 528, constructed 31
of 64, random 8 of 8; cross-revision, suite 1 of 523, constructed 28 of 68, random 7 of 9.
So 39 of 40 (same) and 35 of 36 (cross) inconclusive cases come from cases the oracle
synthesised, not from the test suite's own calls.

The one divergence in the cross run (`Cache.__setitem__(4, 7)`) is the injected defect; it
is not an inconclusive and is out of scope here.

### The bigger limit is coverage, not INCONCLUSIVE

Both defect runs have 7.3-8.2% of hole-free functions compared (`coverage.compared_fraction_of_hole_free`
0.0817 same, 0.0793 cross; `compared` 34 and 33 of 499). `coverage.status_counts` (same):
compared 34, blocked (unexercised) 343, not-translated-fully (holes) 83, blocked
(semantics/transpiler) 19, blocked (value model) 20. Skips, counted in call events:
`skip_unencodable_args` 4179, `skip_unencodable_ret` 2723, `skip_no_instance` 245
(`conformance.json` `skipped`). The case cap (`MAX_TOTAL_CASES`, default 600,
`differential.py:176`) dropped 4228 of 4828 recorded cases (`case_cap`). Within the
unencodable skips (`unencodable_reasons`): `Cache.__getitem__: wide` 4000, remaining
dominated by `local-class-captures` (168 summed) and
`class-identity-unresolved:...dict_keyiterator` 23. These are Python-side encoder refusals
(`differential.py:469` `local-class-captures`, `:499/:511` `container-subclass-state`,
`:506/:512` `wide` with `MAX_ELEMS = 512` at `:183`), and they are not counted as
INCONCLUSIVE at all, so the INCONCLUSIVE share understates how much is unexamined. A
"much smaller inconclusive share" can be reached cheaply by shrinking the population, which
is not an improvement; the honest metric is compared functions and conclusive cases.

## 3. Cause by cause: where the verdict comes from and who can fix it

Verdict path common to all rows: the generated Lean harness runs the case through Core;
an answer of `hole` or `outOfFuel` becomes `{"kind": "incon", "label": lr[1]}` at
`scripts/differential.py:5348-5352`. Missing interpreter answers become
`lean-no-answer` (`:5336-5338`), chunk timeouts a chunk label (`:5421-5422`), a
value-vs-object clash `representation:value-vs-object` (`:5354-5362`), unmodelled exception
payloads (`:5369-5376`) and a heap-graph budget miss `heap-comparison-budget-or-no-answer`
(`:5386-5393`). None of those labels occurs in the checked-in artifacts: every
inconclusive there is a Core `hole`. So in these runs the Python harness is not producing
the INCONCLUSIVE verdicts; Core semantics or the exporter is.

| cause | hole producer | owner | Python-side fix possible? |
|---|---|---|---|
| `field:__enter__:non-object` | `Semantics.lean:2961`, `:2965`, `:2969` (field read on a non-object value). The exporter lowers `with cm:` to `manager.__enter__` then call (`SourceCompiler.scala:7925-7935`). The receiver here is a lock/condition passed in by the case | Core + exporter | Partly. Which of the three branches fires is not verifiable here (no Lean run). If the case builder passes a lock as an opaque/non-object, a Python-side change in the encoder could supply a modelled context-manager object. The robust fix is a Core contract for `threading.Lock/RLock/Condition` enter/exit (same mechanism as the external-base contracts, docs/contracts.md) |
| `call:value:not-callable` | `Semantics.lean:3142-3143`, `:3178-3179` (callee value is neither `fn` nor `clos` nor boxed fn) | Core, possibly harness | Unclear. For `RRCache.popitem` the callee is likely a `choice` argument or attribute that the encoder passes as data. Python-side: tracing/encoding callables as `Val.fn`/closures. I did not verify which values reach this hole |
| `field:inf:non-object` | `Semantics.lean:2961-2969`; `inf` is read off a module-like value (`math.inf`) | Core (Stdlib) | No. Needs a modelled `math.inf` constant, and floats are listed as a value-model gap (`differential.py:5583-5587` "floats, sets, opaque C objects") |
| `call:super` | `Semantics.lean:3099` (`call:{f}` after `Stdlib.builtin` and `Iteration.builtin` both return none). `super` is documented as unmodelled (`Stdlib.lean:2425`, `:2469`) | Core | No. Needs `super()` semantics. Note both hits are in test-defined classes (`tests/`), which a population filter could exclude, but that hides rather than fixes |
| `class-attribute:nested-class` | exporter emits an opaque class attribute for a nested `class` (`SourceCompiler.scala:879`) | Exporter | No |
| `class-definition:decorator-or-metaclass` | exporter barrier for any decorated class (`SourceCompiler.scala:839-840`); here `functools.total_ordering`, see `Autoform/Specs/CachetoolsSpec/Part3.lean:53-62` | Exporter + Core contract | No. Part3.lean:60-62 names the fix (a `total_ordering` contract) |
| `mcall:...warnings.warn:not-a-class-method` | `Semantics.lean:3283`; `warnings` is an external module with no model | Core stdlib | No. Contract `warnings.warn` as an effect-free call |
| `call:type`, `binop:<`, `setField:v:non-object` | `Semantics.lean:3099` (`type` unmodelled builtin), `:206`/`:472` (`binop` on unsupported operand pair), `:3659-3660` | Core | No. One case each |

Older evidence for the 7.1.6 defect model (docs/evidence-cachetools.md:107-125, a prior
run with 165/160 inconclusive of 600) shows a different dominant cause:
`class-attribute:unmodeled-value` (91 `Cache.__setitem__` cases, `_DefaultSize`) and
`class-attribute:external-base:...MutableMapping:popitem` (6). The checked-in json of the
same runs no longer contains those labels (the table at evidence-cachetools.md:16-18 matches
the json, the table at :107-111 does not), so those are historical and are not counted
above. The doc's own statement, evidence-cachetools.md:140-143, is that modelling
`_DefaultSize` is "a transpiler/semantics change, not an oracle change".

## 4. Fix proposals for the top causes

1. `with <lock>:` (`field:__enter__:non-object`, 13 of 40 = 32.5%; 13 of 36 = 36.1%).
   Proposal: add a Core contract for the context-manager protocol of
   `threading.Lock`/`RLock`/`Condition` (enter returns the receiver or true, exit returns
   false, no state change), and have the case builder in `differential.py` encode a lock
   argument as that contract object rather than whatever it encodes today. Step 1 is
   diagnostic and Python-side: run one case with `lean_repr` printed (`adjudicate` stores `"lean_repr": line[:400]` for agree/diverge and for
   `undecidable` verdicts, `:5395-5398`, but the `hole`/`outOfFuel` return at `:5348-5352`
   carries only the label; add `lean_repr` there so the value reaching the hole is visible).
   Expected effect if all 13 flip to conclusive: 13 cases, about 33%.
2. Non-callable callee (`call:value:not-callable`, 7 of 40 = 17.5%; 8 of 36 = 22.2%).
   Proposal: first record which value reaches `Semantics.lean:3142` (same diagnostic as
   above). If it is a callable the encoder passed as data (`RRCache.popitem(choice)`,
   `CountedCondition.wait_for(predicate)`), the fix is in the case builder: encode Python
   callables as function values, or refuse them with `Unencodable` so they count as skips
   instead of INCONCLUSIVE. Refusing is honest but only moves the case out of this
   tally; it does not add coverage.
3. `math.inf` and `super()`, together 10 of 40 = 25%: Core work (a modelled float
   infinity, a `super` builtin). Not Python-side. Both are rare in cachetools proper (5 and
   5 hits are all in `tests/`); fixing them mostly helps test helpers, not library code.
4. Remaining 7 cases (17.5%) are 1-3 cases per cause and are exporter or stdlib-contract
   items; individually small, so they do not justify work before 1-3.

## 5. What "much smaller inconclusive share" requires

Using the same-revision numbers, 40 of 600 is 6.7% of kept cases (and 40 of 600 here is
already far below the README's 133 of 227 = 58.6%). The README ratio depends on a
population of 227 cases with no generation cap pressure and a different AST (209 functions,
suite-traced only), so the two shares are not comparable.

* Fixing causes 1 and 2 (20 of 40) would halve the checked-in INCONCLUSIVE count, but needs
  Core contract work (Lean), which cannot be built or tested on this machine.
* Python-side changes alone (diagnostic logging, encoding callables and locks, raising the
  cap with `AUTOFORM_CASE_CAP`, `MAX_ELEMS`) change coverage and the shape of the tally,
  not what Core can decide. They cannot remove `call:super`, `math.inf`,
  `nested-class`, `decorator-or-metaclass`, or `warnings.warn` holes.
* The larger lever is compared coverage: 33-34 of 416 hole-free functions (about 8%). 343
  functions are "blocked (unexercised)" and 245 methods have "no instance reached by the
  test suite" (`skip_no_instance`, `differential.py:4687-4688`). More conclusive cases need
  receivers for those methods: constructing instances for subclasses (`container-subclass-state`,
  `local-class-captures`) and iterators (`class-identity-unresolved:dict_keyiterator`,
  23 cases). Those are Python-side encoder/snapshot work (`differential.py:469-512`), but
  each unlocked case may then surface new Core holes. That is the unmeasured risk: the
  INCONCLUSIVE share can rise as coverage grows.
* A target should be stated on both axes (for example conclusive cases and compared
  functions), not on the INCONCLUSIVE percentage alone.

## 6. What could not be verified

* The 94 / 0 / 133 on 227 figure (no artifact).
* Which of the three `field:..:non-object` branches (`Semantics.lean:2961`, `:2965`,
  `:2969`) fires for `__enter__`, and which value reaches `call:value:not-callable`: no
  Lean here and the artifact stores no `lean_repr` for inconclusive cases.
* That causes in the 227-case run match the defect runs' ranking.
* The effect of any proposed fix; none was implemented.
