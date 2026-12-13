# Evidence for LinuxCrypto (linux/crypto, C, 1,955 functions)

> **Unpinned on 2026-10-10 (docs/integrity.md, "Input availability").** The
> `artifact-manifest.json` entry for `LinuxCrypto` was removed: `ast-LinuxCrypto.json` was never
> tracked, the `/tmp/final-LinuxCrypto.json` it pointed at no longer exists on any machine,
> its source revision was never recorded, and the exporter has changed since, so
> nothing in the repository can regenerate or verify the artifact this document
> measures. `scripts/check_render.py` no longer reports it and CI no longer
> allow-lists it. Everything below is a dated measurement of an artifact the
> repository no longer pins; re-landing `LinuxCrypto` means a new corpus with a recorded
> source revision, not a refresh of these numbers.

> **Staleness notice added during the merge (STRATEGY.md §40).** The figures in this
> document were produced against the `Autoform/Generated/<M>.lean` that was committed at
> the time. That module has since been re-rendered: every large corpus's committed render
> was behind its neutral AST, and all five were regenerated and re-pinned in
> `artifact-manifest.json`. The counts below therefore describe the *previous* render.
> `core_oracle.py`'s own body-staleness gate is what makes this visible rather than
> silent; re-running it against the current module is the way to refresh these numbers,
> and until that is done they should be read as a dated measurement, not as today's.


First ledger, assurance case and execution-oracle run for one of the five large corpora.
Before this, all 108 theorems and every conformance number in the repo were about one
238-function Python library. `ledger-*.json` and `sacm-*.json` are gitignored, so the
numbers are transcribed into the committed `evidence-LinuxCrypto.json`;
`core-oracle-LinuxCrypto.json` is committed in full. Headline: of a 318-function
verifiable core, 182 never holed, and 154 of those have an empty body, leaving 28.

> **Correction (see STRATEGY.md §40).** The "108 theorems" figure above was a `grep` count. No `Autoform/SpecsGen/*.lean` module was in the build, and `SpecsGen/Cachetools.lean` -- the 79 of those 108 that were about `cachetools` -- does not elaborate: its whole-table `tryFinally`-free premise became false when the exporter learned to translate `try/finally`. Run `scripts/check_specs.py` for the current, elaboration-based count.

```mermaid
flowchart LR
  A["1,955 functions"] --> B["692 hole-free (35%)"]
  B --> C["318 core (16%)"]
  C --> D["182 never holed"]
  C --> E["136 holed"]
  D --> F["154 empty body"]
  D --> G["28 do anything (1.4%)"]
```

Reproduce:

```sh
sed 's/@MODULE@/LinuxCrypto/g' scripts/ledger.lean.tmpl > /tmp/L.lean
lake env lean --run /tmp/L.lean                       # 3 s; writes ledger-LinuxCrypto.json
cp /tmp/final-LinuxCrypto.json ast-LinuxCrypto.json   # 14.8 MB, not committed
python3 scripts/core_oracle.py ast-LinuxCrypto.json LinuxCrypto --no-tests -n 12 \
        --out core-oracle-LinuxCrypto.json            # 9 min, 3,816 cases
python3 scripts/sacm.py --module LinuxCrypto --root <dir holding the three artifacts>
```

## The claim, and what execution did to it

| figure | value | how it was obtained |
|---|--:|---|
| functions translated | 1,955 | ledger |
| hole-free (static upper bound) | 692 (35%) | ledger |
| **verifiable core** (hole-free AND call-closed) | **318** (16%) | ledger |
| dynamic-hole risk | 18,541 constructs | ledger |
| core functions actually executed | 318 / 318 (100%) | oracle, 3,816 synthetic cases |
| **never holed when run** | **182** (57% of the claim) | oracle |
| holed on some input | 136 | oracle |
| holed on a *real* recorded input | 0 — **there are no real inputs** | oracle |
| **survivors with a semantically empty body** | **154 of 182** | recomputed from the AST |
| **survivors that do anything at all** | **28** (1.4% of the module) | recomputed from the AST |

Static overstatement of runtime hole-freedom: **1.75x** (318 → 182), or **11.4x**
(318 → 28) once empty bodies are excluded. Python (cachetools): 2.47x (74 → 30). C's
ratio looks better only because its static core is already small; it is not better, it
is emptier.

The 154 empty bodies are a transpiler artifact: Joern materialises `EXPORT_SYMBOL`,
`DEFINE_MUTEX`, `MODULE_ALIAS_CRYPTO`, `DECLARE_WORK` and per-file `<global>` nodes as
functions with no body. All 154 land in the survivor set (0 of the 136 refuted functions
has an empty body) and are counted inside the 1,955 / 692 / 318 figures. An empty body
cannot hole; it also cannot be evidence.

## Why the refutations happen

Top runtime hole labels over the claimed core: `unop:-` (298), `op:indirection:pointer`
(96), `control:FOR` (84), `field:sk:non-object` (84), `call:crypto_skcipher_reqtfm` (72),
`call:ahash_request_ctx` (60), `op:alloc:array-decl` (48).

```mermaid
flowchart LR
  R["136 refuted"] --> H["29 only field:X:non-object<br/>synthetic int for struct pointer<br/>weaker evidence (§27)"]
  R --> K["107 constructs no argument avoids"]
```

* **`call:` labels refute call closure itself.** `crypto_skcipher_reqtfm`,
  `ahash_request_ctx` and `kpp_tfm_ctx` fail to resolve at runtime *inside functions the
  ledger declared call-closed*. Call closure was correction number two to "hole-free";
  it is now measured as overstated in its own right.
* The 29 hole only on `field:X:non-object` / `setField:X:non-object`; the apparatus chose
  that argument shape.

## Assurance case

Top claim `G1` is **UNDEVELOPED**. Nothing was tuned to make a goal green.

| goal | status | why |
|---|---|---|
| G2 semantics + transpiler agree with the real runtime | UNDEVELOPED | `conformance.json` absent — no differential run has ever been made for a C corpus |
| G3 every function translated without holes | UNSUPPORTED | 1,263 / 1,955 functions carry ≥1 hole; 5,884 occurrences over 370 causes |
| G3.1 the 318-function core is statically hole-free and call-closed | SUPPORTED (STATIC), COUNTERED | evidence E6, countered by D3.1 |
| G3.2 the core is hole-free at RUNTIME | **DEFEATED** | execution: 182 / 318 |
| G4 specifications are non-vacuous | UNDEVELOPED | no mutation run for this module |
| G5 theorems kernel-checked, no unsound axiom | UNDEVELOPED | there are no theorems about LinuxCrypto |

`sacm.py` reads the fixed filename `core-oracle.json` and checks its `module` tag. Run
from the repo root it reports G3.2 UNSUPPORTED at 0% coverage, because the tracked
`core-oracle.json` is tagged `Cachetools`. That provenance check is correct — the
per-module filename is the gap — so the case above was produced with `--root` pointing at
a directory holding this module's three artifacts.

## Harness bug fixed (loudly)

`scripts/core_oracle.py`'s Lean harness called
`applyFunc ctx fuel h fn self args` after `applyFunc` gained a trailing keyword-argument
parameter. The scratch module did not elaborate, so **Lean answered nothing for every
case**; the run would have reported 318/318 INCONCLUSIVE and zero refutations on a
corpus where 136 functions demonstrably hole. Fixed by passing `[]`, and by a smoke gate
that aborts with Lean's diagnostics if the first case produces no answer.

`scripts/differential.py` emits the same stale call and is owned by another agent this
session; it was **not** touched and will fail the same way until updated.
