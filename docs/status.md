# Status, measured results and the trust chain

Everything here is a measurement or a claim that a test binds to an artifact (`scripts/check_docs.py`, `tests/test_documentation_claims.py`). Moved from the top-level README on 2026-12-15; nothing was removed.

> **Numbers in this file go stale.** A dozen artifacts describe the same metrics and they
> drift apart. Regenerate rather than trust:
> `./autoform.sh <src> <Name>` prints the ledger; `python3 scripts/sacm.py --module <Name>`
> prints the assurance case. `docs/` explains what each number means.

## Verified end to end

| Corpus | Language | Functions | Verifiable core | Conformance vs real runtime |
|---|---|---|---|---|
| `cachetools` (real repo) | Python | see below | see below | see below |
| stress corpus | Python | 6 | 6 (100%) | **30/30 (100%)** vs CPython |
| sample | Python | 5 | 2 (40%) | **10/10 (100%)** vs CPython |
| ctest | C | 5 | 5 (100%) | **25/25 (100%)** vs `cc` |
| shortcircuit | Python | 1 | 1 (100%) | **6/6 (100%)** vs CPython |

The generated Lean in these runs type-checks. Hole-free functions are candidates for
verification; that classification alone proves neither source equivalence nor correctness
for all inputs. The generated theorem statements and guarantee reports define the scope.

Three figures are reported, because one number would mislead (`STRATEGY.md` §17):
**hole-free** (no static holes) is an upper bound; **call-closed** additionally requires
every callee to resolve inside the program, and is the verifiable core;
**dynamic-hole risk** counts constructs that can still hole on some input.
Static hole-freedom does not imply the interpreter never holes — an untranslated callee
is invisible in the AST.

## Trust chain

Every link is mechanically checked, and each check is a different kind of oracle:

| link | oracle | status |
|---|---|---|
| semantics matches the real runtime | differential testing vs CPython / `cc` | `conformance.json`: **245 agree, 0 divergences, 315 INCONCLUSIVE** on `cachetools` v7.1.7 re-exported by the current exporter (basis `python-exception-guards-v3`); 219/0/306 before the object-protocol work, 209/0/256 on the previous artifact. Coverage, not agreement, is the limit — re-measure with `scripts/differential.py ast-Cachetools.json <src> Cachetools` |
| specifications constrain behaviour | source-level mutation gate | **78/88 (88.6%)** on `Autoform/Generated/Cachetools.lean`, 10 survivors all analysed; **24/27** on `Autoform/Lang/Imp/*` with per-theorem attribution working (`mutation-Imp.json`) |
| proofs depend on no unsound axiom | axiom sweep over every declaration | clean — `propext`, `Quot.sound`, `Classical.choice` only; declaration count lives in `audit.json` (6,887 at the last recorded run, 2026-09-21; re-measure with `scripts/audit_all.py --strict`) |
| `.olean`s match a kernel replay | `leanchecker --fresh` | VERIFIED |
| untranslated code is declared | hole counting + SACM assumptions | 3 holes, all named |
| every AST names the exporter that made it | `scripts/check_provenance.py` | **0 violations**; 0 of 14 tracked ASTs attributed, all 14 named in `provenance/unattributed.json` with a reason |

The second row used to read "100%, HAS TEETH". That number was an artifact of the gate,
not a property of the specifications: `scripts/mutate.py`'s `error_lines` regex matched
the *older* Lean diagnostic format, so on this toolchain it never matched anything and
every "kill" came from the coarse "the build failed, credit all theorems" fallback. There
was no per-theorem attribution behind it. The on-subject score against
`Autoform/Generated/Cachetools.lean` is 78/88, with all 10 survivors analysed — 4 are
docstring deletions, 1 is an observably identical `.ret unit` → `.expr unit`, 2 are
operand swaps under a self-comparison witness, 2 sit behind a `Stmt.hole`. G4 is recorded
UNSUPPORTED rather than suppressing the equivalent mutants to turn it green.

The first row used to read "100% on all corpora", which was wrong in both directions.

It was wrong to say 100%, because the denominator is small: `conformance.json` compares
cases, not functions, and 256 of them are INCONCLUSIVE — a value the harness cannot
encode (`skip_unencodable_ret`), a receiver it cannot build (`skip_no_instance`), or a
hole reached during the run (`call:set`, `call:type`, `mcall:warnings.warn`,
`expr:genExp` are the current ones). **The limit is reach, not agreement.** A conformance
rate quoted without its coverage is the self-flattering metric this project keeps
finding — and the byte-identical result after the container switchover is the same
lesson from the other side: a real capability can leave the number exactly where it was.

It was then briefly wrong in the other direction: an intermediate run reported 5
divergences, and this file attributed them to `class _HashedTuple(tuple)`. That
attribution was false. All five were an artifact of a **concurrent mutation run** holding
`Autoform/Generated/Cachetools.lean` — `_DefaultSize.pop` was a live mutant returning 0
instead of 1, and it is in that run's `decls` list. The harness now detects the
`.mutate-backup` sentinel, sets `build_stable: false`, and refuses to let a mutated module
be read as a divergence. See STRATEGY.md §33.

The `_HashedTuple` gap is real but separate: Core has no inheritance from builtin types,
so instances are opaque `Val.ref`s while CPython's instance *is* a tuple. It surfaces as
a counted `representation:value-vs-object` INCONCLUSIVE, not as a divergence, because the
oracle cannot compare the two encodings.

`leanchecker` ships with the Lean toolchain (v4.28.0+) — `lean4checker` is deprecated and
there is no Homebrew formula. **Use `--fresh`**: without it the checker can silently pass
a root module that has only imports, which is `Autoform.lean`'s shape.

## Not yet built

Source coverage's four long-standing gaps now stand differently, and each claim below is
a measurement rather than an impression:

* **Mutable containers — done.** A Python list or dict literal allocates; containers have
  identity; `a = [1,2]; b = a; b[0] = 9` makes `a[0]` nine, as in CPython. See
  [the migration](boxed-containers.md).
* **Cross-scope writes — done** for the case where the binding dominates the capture.
  `nonlocal` is boxed in the defining scope and shared with the closure; anything else
  still holes ([§11](languages.md)).
* **Calling conventions — done.** Literal, in-program-function, module-attribute and
  class-attribute-sentinel defaults all bind (`Cache.pop(default=__marker)` is seeded
  from the heap where the binding happens), as do `@staticmethod`, `@classmethod` and
  `@property` definitions and recovered signatures; a receiver followed by nothing but
  `*args, **kwargs` binds too, and a callee that is a run-time value (`Expr.callValue`)
  is called. Every calling shape `cachetools` uses translates.
* **Language-specific numeric behavior — no open divergence.** The differential suite was
  run across the whole language matrix against real runtimes: 5 passed, 2 xfailed, and
  neither xfail is numeric ([typed numerics](typed-numerics.md)).

`Val.float` is now wired into Core semantics; that does not establish coverage of all
source float operations or machine floating-point instructions. Boundary contracts exist,
but partially translated programs still need explicit assumptions and satisfiability
evidence.
See [the source-language measurements](languages.md) and
[the machine-code gap list](machine-code.md#remaining-work-toward-arbitrary-codebases)
for the scope of the remaining work, and [the goal statement](GOAL-arbitrary-codebases.md)
for the bar it is measured against — eight milestones, each with the artifact that
proves it and the gate that fails if it regresses.

**The Python gaps, measured rather than listed.** A gap list without counts invites
picking the easy one. The table below is a **snapshot to re-measure, not a current
figure**: passes close labels concurrently, and a count in prose is stale the day it is
written. Last measured 2026-09-21 on `cachetools` v7.1.7 with the exporter at that
commit: **3 holes across 2 of 209 functions**, down from 134 across 111 at the start of
the pass (22 across 20 after the re-land that morning; 97 across 74 midway, when 18 had
been *added* because they were concealing a wrong answer). Reproduce it before quoting it:

```sh
# from a checkout of cachetools v7.1.7 with src/cachetools as the export root
./autoform.sh /path/to/src Cachetools          # stage 3 leaves ast-Cachetools.json
python3 scripts/lang_matrix.py ast-Cachetools.json   # holes by cause, per corpus
```

| label | holes (snapshot) | what would close it |
|---|---|---|
| `call:python-receiver-signature` | 0 (was 11) | every one was `def f(self, *args, **kwargs)` — a receiver followed by nothing but collectors (`_TimedCache.get/pop/setdefault`, the six `Descriptor.Wrapper.__call__`s, the two descriptor bases). **Done** since this snapshot: the stripped receiver's name travels in the signature (`receiverName`) and `kwargsRejected` refuses the `self=` keyword that `**kwargs` used to be able to swallow — the only thing the refusal was protecting (`#guard`s in `Semantics.lean`, `tests/test_python_receivers.py`). What still holes is a method with no ordinary first positional `self` (`def f()`, `def f(*, self)`, `def f(*self)`) or one named otherwise (`def f(receiver, a)`); re-measure to see the count move. Was 23 |
| `call:computed-callee` | 0 (was 6) | `_cache.decorator` and the five `*_cache` factories call a closure chosen by a branch — the callee is a run-time value, not a name. `Expr.callValue` applies what the callee evaluates to (a function, closure or boxed function object; a class value constructs an instance) and holes `call:value:not-callable` on anything else; the exporter emits it for a callee that is itself a call |
| `op:stringExpressionList:non-literal-part` | 3 — the last label standing | f-strings whose parts are not literals (the `_DescriptorBase` deprecation messages) — `str()` of an arbitrary value is the `__str__`/`__repr__` protocol, which Core does not model |
| `expr:genExp` | 0 (was 2) | Historical eager consumer lowering removes these static holes, but does not establish faithful lazy behavior: early stopping, interleaved effects and consumer errors can differ. Stored or returned generator expressions keep the hole. Ordinary generator functions now use suspended frames; generator-expression lowering still needs replacement ([§10.6](languages.md), [recovery](interpreter-recovery.md)). |
| `control:TRY-exception-representation` | 0 | **done** (was 34). The guard was standing in for a proof; `ExcSafe.lean` is the proof — under `.python` every exception Core raises names a represented class, by simultaneous induction over the interpreter ([§10](languages.md)) |
| `call:python-property-access` | 0 | **done** (was 21). The getter runs: a `.field` read that misses the instance and names a `@property` of the receiver's class calls it (`Program.properties`), proved fuel-monotone; `Cache.maxsize`/`currsize` now translate and their theorems survived the re-land unchanged |
| `call:python-defaults` | 0 | **done** (53 → 0). Literals, in-program functions and module attributes bind at the call; the class-attribute sentinel `Cache.pop(default=__marker)` is seeded from the heap at bind time (`classAttrDefaults`) |
| `op:delete-index` | 0 | **done.** `del xs[i]` / `del d[k]` emit `Stmt.delIndex` on the boxed container; slices (`xs[a:b]`, `xs[a:b] = ys`, `del xs[a:b]`) landed with them, checked against CPython ([docs/boxed-containers.md](boxed-containers.md)) |
| `scope:nonlocal-write` | 0 | **done.** The enclosing scope boxes the name, the closure shares the cell. Refused unless the binding dominates the capture — bound at top level before the first nested `def` — because a box that does not exist yet cannot be captured ([§10](languages.md)) |

Each is a feature, not a fix. Two things this table is for: it is the reason
[re-exporting the tracked corpora was measured as a coverage regression rather than an
integrity fix](integrity.md) — at 134 holes it was; at 97 it is closer — and it is
the order to work in.
