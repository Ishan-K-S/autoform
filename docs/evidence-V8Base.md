# Evidence — V8Base (C++, `v8/src/base`)

> **Staleness notice added during the merge (STRATEGY.md §40).** The figures in this
> document were produced against the `Autoform/Generated/<M>.lean` that was committed at
> the time. That module has since been re-rendered: every large corpus's committed render
> was behind its neutral AST, and all five were regenerated and re-pinned in
> `artifact-manifest.json`. The counts below therefore describe the *previous* render.
> `core_oracle.py`'s own body-staleness gate is what makes this visible rather than
> silent; re-running it against the current module is the way to refresh these numbers,
> and until that is done they should be read as a dated measurement, not as today's.

First ledger + assurance case + execution oracle for one of the five large corpora
(before, only `cachetools` (238 Python functions) and toy modules had all three, so
12,700 of 12,946 translated functions had no coverage claim). Of 1920 functions, 807 (42%)
are statically claimed verifiable; 682 never holed on 12 synthetic inputs, 125 did
(1.18x overstatement vs ~2.5x on Python). Top assurance claim stays UNDEVELOPED.

```mermaid
flowchart LR
  A["1920 functions"] --> B["1290 hole-free (67%)"]
  B --> C["807 core: hole-free<br/>and call-closed (42%)"]
  C --> D["682 never holed (84%)"]
  C --> E["125 holed on some input"]
  E --> F["89 hole on every input"]
```

`ledger-V8Base.json` and `sacm-V8Base.json` are gitignored (`ledger-*.json`,
`sacm-*.json`), so their numbers are recorded here. Committed: `ast-V8Base.json` (the
neutral AST the module is rendered from) and `core-oracle-V8Base.json` (every refuted
function, its hole labels, and the inputs that reached them).

Regenerate:

```
sed s/@MODULE@/V8Base/g scripts/ledger.lean.tmpl > /tmp/L.lean && lake env lean --run /tmp/L.lean
python3 scripts/core_oracle.py ast-V8Base.json V8Base -n 12 --no-tests --chunk 120 \
        --out core-oracle-V8Base.json
python3 scripts/sacm.py --module V8Base            # with core-oracle-V8Base.json as core-oracle.json
```

## 1. Trust ledger

| | V8Base | cachetools (for scale) |
|---|---|---|
| functions translated | 1920 | 238 |
| AST nodes | 24,755 | — |
| holes | 1513 (6% of nodes) | — |
| hole-free (static upper bound) | 1290 / 1920 (67%) | 165 / 238 |
| **verifiable core** (hole-free AND call-closed) | **807 / 1920 (42%)** | 74 / 238 |
| dynamic-hole risk | 6240 constructs may hole at runtime | 971 |

Wall clock: **4.3 s**, not the quadratic blow-up seen on Django's 10k functions (363 s).
`Ctx.resolve` is still O(n) per lookup; 1920 functions is simply small enough.

Top hole causes (79 distinct labels in all):

| cause | count |
|---|---|
| `expr:CONTROL_STRUCTURE:DO` | 137 |
| `op:cast:opaque-type` | 98 |
| `assign:lhs:indirection` | 94 |
| `op:cast:pointer` | 84 |
| `op:alloc:ctor-unresolved-class` | 80 |
| `op:indirection:pointer` | 75 |
| `op:addressOf:local:opaque-type` | 70 |
| `op:and` | 59 |
| `op:arithmeticShiftRight` | 58 |
| `op:sizeOf` | 57 |
| `control:FOR` | 56 |

Cheapest remaining work: bit-twiddling operators (`op:and`, `op:arithmeticShiftRight`,
`op:shiftLeft`, `op:or`), ordinary total operations on fixed-width integers.

## 2. Assurance case (`scripts/sacm.py --module V8Base`)

Top claim **G1: UNDEVELOPED** — 1513 unresolved holes carried as assumptions, and
faithfulness not established over the module.

```mermaid
flowchart TD
  G1["G1 UNDEVELOPED"] --> G2["G2 faithfulness<br/>UNDEVELOPED"]
  G1 --> G3["G3 no holes<br/>UNSUPPORTED"]
  G1 --> G4["G4 non-vacuous specs<br/>UNDEVELOPED"]
  G1 --> G5["G5 no unsound axiom<br/>WEAK"]
  G3 --> G31["G3.1 static core<br/>SUPPORTED, countered"]
  G3 --> G32["G3.2 runtime core<br/>DEFEATED (84.5%)"]
```

| goal | status | why |
|---|---|---|
| G2 translation faithfulness | UNDEVELOPED | `conformance.json` absent; the differential harness traces a *Python* test suite and C++ has no equivalent path — an unbuilt capability, not a missed run. |
| G3 every function translated without holes | **UNSUPPORTED** | 630/1920 functions carry at least one hole; 1513 occurrences over 79 causes. |
| G3.1 the 807-function core is statically hole-free and call-closed | SUPPORTED, then **countered** | evidence E6 (ledger); defeater D3.1 below. |
| G3.2 the core is hole-free at RUNTIME | **DEFEATED** (coverage 84.5%) | by execution: 682 of 807 never holed, 125 did. |
| G4 specifications non-vacuous | UNDEVELOPED | `mutation.json` absent; no source-level mutation gate, and no V8Base specifications exist to mutate. |
| G5 no unsound axiom | WEAK | `audit.json` is repo-wide: 2741 declarations on `Classical.choice, Quot.sound, propext`, kernel-replayed fresh by `leanchecker`. **No theorem about V8Base exists**, so nothing is attributable to this module; WEAK is the honest reading. |

Nothing was tuned to make a goal green; G3/G3.2 are red because execution says so.

## 3. Execution oracle — the number this exercise existed to produce

`scripts/core_oracle.py` runs the claimed core instead of describing it: 807 functions ×
12 synthetic inputs = 9684 cases, fuel 5000, every case answered by the interpreter.

| | V8Base (C++) | cachetools (Python) |
|---|---|---|
| claimed verifiable core | 807 | 74 |
| exercised at all | 807 (100%) | 74 |
| **never holed on any input tried** | **682 (84%)** | 30 (41%) |
| holed on some input | **125** | 44 |
| holed on an input from the project's own test suite | **0 — see denominator below** | 21 |
| inconclusive (never exercised) | 0 | — |
| **static-over-runtime overstatement** | **1.18×** | ~2.5× |

The cachetools column is the committed `core-oracle.json`, an earlier revision of that
module (238 functions, core 74); the module in the tree today has 208 functions and a
100-function core. Quoted for order of magnitude, not as a same-revision comparison.

**C++ overstates by 1.18×, not 2.5×.** cachetools' core is full of dict/attribute
polymorphism that only a value can settle; V8Base's is dominated by small arithmetic
functions whose static hole-freedom survives execution. Holes are *denser* in C++ overall
(1513 over 1920 functions) but concentrated outside the core.

### The denominator, stated

`holed_on_a_real_input = 0` is **not** evidence that no real input holes. It is
`0 / 0`: **zero functions were exercised with a recorded input**, because
`differential.py`'s tracer imports a Python test suite and V8's C++ tests have no such
path. Every one of the 9684 cases is synthetic.

* the 125 refutations are sound (the interpreter *did* hole);
* the 682 survivors are "never holed over 12 synthetic inputs each", weaker than
  cachetools' survivors, some of which faced real-suite arguments.

### How much of the refutation is the harness?

Of the 125 refuted functions, 55 hole *only* with `field:<name>:non-object` labels:

```mermaid
flowchart LR
  R["125 refuted"] --> O["55 only<br/>field:non-object"]
  R --> X["70 other"]
  O --> H["10 receiver fields<br/>harness may be at fault"]
  O --> N["45 namespace/static lookups<br/>no receiver shape fixes"]
```

- 10: receiver fields (V8's trailing-underscore convention: `initialized_`, `timer_`,
  `address_`, `vmar_`); a wrongly shaped synthetic receiver could be at fault.
- 45: namespace-level or static lookups (`nullopt`, `FromLittleEndian`, `bit_cast`,
  `kExitWithSuccessAndIgnoreDcheckFailures`), modelled as field access on a non-object;
  no receiver shape would fix them.

So the harness-risk band is **10 of 125 refutations at most**, and the corrected core is
between 682 and 692.

Runtime hole labels, most frequent first: `field:nullopt:non-object` (144),
`field:FromLittleEndian:non-object` (144), `call:DCHECK` (84), `binop:+` (68),
`index:unsupported` (64), `op:sizeOf` (60), `field:initialized_:non-object` (48),
`unop:cast:u64` (47), `call:IsNull` (36), `field:bit_cast:non-object` (36).

89 of the 125 hole on *every* input tried (unconditionally broken, not input-dependent).

## 4. Three harness bugs found on the way (all in `scripts/core_oracle.py`)

Each made the oracle quieter than the truth.

| # | bug | effect | fix |
|---|---|---|---|
| 1 | **The driver did not type-check.** `applyFunc` gained a sixth explicit parameter (keyword arguments); the driver still passed five, so `.2` was a projection on a function. | Every case failed to elaborate; all 807 functions would have been INCONCLUSIVE — reads as "nothing refuted". | Fixed; an explicit abort now fires when zero cases of a non-empty run get an answer. |
| 2 | **Receiver fields harvested only from Python names.** `class_fields` matched `file.py:<module>.Class.method` and returned `{}` for every C++ class. | Every synthetic receiver was fieldless and every `self.f` access holed — charging the module for holes the harness manufactured (STRATEGY.md §27). | Class-name derivation now shared with `synth_cases`; it cuts the C++ signature off before splitting, which also fixes classes being read out of a parameter list (`Get:optional(v8.base.X*)`). |
| 3 | **Freshness gate compared only function-name sets.** `/tmp/final-V8Base.json`, the AST this task was pointed at, was one transpiler commit behind the module — 2055 holes against the module's 1513 — and the gate passed in silence because the names matched. | Stale AST accepted silently. | Now also compares a body-derived fingerprint (total hole count, `hole` + `holeS`) and says DISAGREE loudly; recorded as `ast_body_staleness`. The AST committed here is a fresh export from `v8run/base.cpg` and agrees with the module exactly: 1513 = 1513. |
