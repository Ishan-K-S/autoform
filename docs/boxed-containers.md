# Boxed containers for Core

**Status: steps 1-5 and THE SWITCHOVER are landed; the migration this document describes is complete, for Python AND JavaScript.** Under either dialect a list or dict literal allocates into the heap, containers have identity, `setIndex`/`delIndex` and every `MethodResult.mutating` builtin write through the payload, iteration re-reads the container and a dict raises `RuntimeError` when it changes mid-loop, and `==`/`is` distinguish equal contents from the same object. Aliasing works — `a = [1,2]; b = a; b[0] = 9` makes `a[0]` nine, as in CPython — and each of those claims is a `#guard` in `Semantics.lean` (`aliasProg`, `setIdx*`, `delIdx*`, `mcallOn`, `shrinkLoop`), checked on every build. Slices — §9 item 3 — are landed too: `xs[a:b]`, `xs[a:b] = ys` and `del xs[a:b]`, checked against CPython. Under every other dialect a container literal is still a value, on purpose: a C aggregate initializer has no identity to share. Read this before changing `Syntax.lean` or `Semantics.lean`; the history below explains why each piece has the shape it has, and §6b records the two ways it nearly went wrong.

```mermaid
flowchart LR
  L["literal [1,2] / {}"] -->|".python / .javascript"| A["alloc Obj with payload<br/>-> Val.ref r"]
  L -->|"other dialects"| V["stays a value<br/>(C aggregate: no identity)"]
  A --> M["setIndex / delIndex /<br/>mutating mcall: Heap.setPayload r"]
  A --> I["iteration re-reads payload<br/>(execForRef)"]
  A --> Q["== : Val.eqPy (heap)<br/>is : Val.identical"]
```

Landed state of the remaining pieces:

- The exporter side of deletion is landed: the `<operator>.delete` case of `cartographer/compiler/SourceCompiler.scala` emits `delIndex` and `delSlice` under Python. Still holes: the §9 items that stay holes by design; `op:delete-index` / `op:delete-slice` under every *other* dialect, where a container is a value with no identity to delete from (§2); `op:delete-field` and `op:delete-shape` under all dialects.
- The switchover's effect on the oracle was measured and is recorded in §6c: byte-identical, and that is the result.
- **Step 2 landed WITHOUT re-typing `applyBinop`**, which this document proposed and which was the wrong trade: 155 call sites, and it destroys the reducible scalar path that `Refine.lean`'s `evalSimp` lemmas and every `decide`-based generated theorem depend on. `Val.eqPy` is instead diverted to at the ONE `evalExpr` call site where a ref can appear, behind a named guard `binopNeedsHeap`. Twelve proofs needed repair rather than a hundred; `applyBinop` keeps its heap-free signature. Read §5 with that substitution in mind.
- **Comparison fuel must NOT come from the evaluator's fuel.** Threading `evalExpr`'s fuel into `Val.eqPy` makes a `binop`'s value depend on the fuel budget, which breaks `evalExpr_pure_fuel_indep` outright -- the pure fragment includes `binop`. `Val.eqFuel h = h.length + 64` is derived from the heap, which is equal across two runs differing only in evaluator fuel because the pure fragment is heap-inert.
- **The `Val.eqPy` half IS landed.** (An older paragraph in this document said it was not; that was true when written.) `Val.eqPy`/`eqPyL`/`eqPyP` are defined in `Syntax.lean` and diverted to from the one `evalExpr` call site behind `binopNeedsHeap`. It handles `.ref` operands through `Heap.payload`, with reference identity short-circuiting first, and is checked against CPython: two distinct refs with equal payloads are `==`, unequal payloads are not, and `a == a` is true without descending. The largest mechanical cost this document anticipated has been paid.
- **Step 2 split into two halves that are NOT equally separable.** `Val.identical` (the `is` half, §5) landed first: total, heap-free, one call site, and it made `is` strictly more honest at no cost to the oracle (35 compared / 169-174 agree, unchanged). The `Val.eqPy` half was held as the largest mechanical cost of the design -- `Val.beq` is structurally recursive and reducible by `rfl`/`decide`, which `Refine.lean` depends on, so re-typing it to take a heap and fuel cannot be sliced into a piece that leaves the corpora verifying.
- **Step 1** (`Payload`/`version` on `Obj`, `Heap.payload`/`setPayload`) is in the tree and INERT: nothing constructs a payload other than `.none`. Zero proof changes, zero corpus regeneration, oracle unchanged at 35 compared / 169-174 agree, which is the check that it is really inert. It landed separately for the reason §10 gives -- the numbers move at step 3, and a number that moves two steps after the field appeared cannot be blamed on the field.

**Problem.** `Val.list`, `Val.tuple` and `Val.dict` are *values*. Python's are *objects*. The consequences are all visible in the ledger and the oracle:

| symptom | where | size |
|---|---|---|
| `Stmt.setIndex` is an unconditional hole | `Semantics.lean:608` | `setIndex:immutable-containers` |
| `del d[k]` / `del xs[a:b]` are holes | transpiler | `op:delete-index`, `op:delete-slice` |
| `list.append` / `dict.pop` implemented but unwireable | `Stdlib.lean:376` | `MethodResult.mutating` |
| `dict`/`tuple`-subclass receivers refused by the oracle | `differential.py` | `skip_self_not_object` 1,361 |
| `==` cannot distinguish "equal" from "the same object" | `Val.beq` | see §5 |

All five are one defect. This document specifies the proposed fix, what it would cost, and what it would not fix.

---

## 1. The representation

Containers move into the existing heap. No new heap, no new address space, no `Ref` namespace split — `Val.ref` already means "a mutable thing with identity", which is exactly what a Python list is. The change is to `Obj`, not to `Val`:

```lean
/-- The mutable container payload an object carries, if any. -/
inductive Payload where
  | none                              -- an ordinary instance
  | list  : List Val → Payload        -- `list`, and `list` subclasses
  | dict  : List (Val × Val) → Payload -- `dict`, and `dict` subclasses
  | tuple : List Val → Payload        -- `tuple` *subclass* instances only (see §2)
  deriving Repr, Inhabited

structure Obj where
  cls      : String
  fields   : List (String × Val)
  captured : List (String × Val) := []
  payload  : Payload := .none
  /-- Bumped by every mutation. Iterators record it; a change during iteration is
  CPython's `RuntimeError: dictionary changed size during iteration`. See §6. -/
  version  : Nat := 0
  deriving Repr, Inhabited
```

`[1, 2]` evaluates to `Val.ref r` where the heap cell at `r` is `⟨"list", [], [], .list [.int 1, .int 2], 0⟩`. `{}` likewise with `cls := "dict"`.

### Why a payload on `Obj`, and not a new `Val.box` constructor

A payload on `Obj` closes `skip_self_not_object`; a separate box does not. `cachetools.Cache` is a `dict` subclass; `_HashedTuple` is a `tuple` subclass. Under a separate `Val.box`, such an instance is *both* an object (it has `__dict__` fields and a class) and a container, so it has to be encoded as one or the other — which is why the oracle refuses 1,361 cases today. With the payload on `Obj`, it is one heap cell: `cls := "Cache"`, its own `fields`, and `payload := .dict [...]`. Method dispatch resolves in Python's order:

```mermaid
flowchart LR
  C["mcall on .ref r"] --> U{"1. Ctx.resolveMethod<br/>obj.cls name"}
  U -->|"found"| UM["user class wins<br/>(Cache.__getitem__)"]
  U -->|"miss"| S{"2. Stdlib.method<br/>on payload"}
  S -->|"found"| SM["builtin behaviour"]
  S -->|"none"| H["3. mcall:name hole"]
```

Step 1 is `Ctx.resolveMethod obj.cls name`. That is the MRO for a one-level subclass, which is all Core can represent anyway, and the same precedence `Stdlib.lean` already documents ("must be consulted **only after** the interpreter's own class dispatch fails").

### Tuples stay values

`Val.tuple` is **not** boxed. Tuples are immutable and hashable; no method can change one, so value semantics is observationally equivalent to boxing *except* for `is` and `id`. Rather than pay allocation on every dict key and lose structural key comparison, immutability is preserved by construction — there is nowhere to write — and the one observable difference is made a hole:

* `a is b` where either side is an unboxed value (`int`, `str`, `bool`, `float`, `tuple`) → `Expr.hole "is:unboxed-value-identity"`. CPython interns small ints, some strings and no tuples, all implementation-defined; the same refusal `Stdlib.lean` already makes for `id()` and `hash()`.

`Payload.tuple` exists only for *subclass* instances, which do have identity and a class, and it admits no mutating methods.

### `Heap` operations added

```lean
def Heap.payload   (h : Heap) (r : Ref) : Payload
def Heap.setPayload (h : Heap) (r : Ref) (p : Payload) : Heap   -- also bumps `version`
```

`setPayload` **replaces**, unlike `Heap.setField`, which prepends and shadows. Shadowing a payload would make the object's size grow without bound under `xs.append` in a loop.

---

## 2. What the operations then mean

### The rule the design depends on

> **After the receiver expression has been evaluated to a `Val.ref`, the expression is
> never looked at again.** Mutation is `Heap.setPayload r …`. No mutation path may
> mention `Expr`.

This avoids the trap the stdlib work measured. The CPG desugars

```python
self.__data.pop(k)
```

into

```
tmp0 = self._Cache__data
tmp0.pop(k)
```

```mermaid
sequenceDiagram
  participant S as self._Cache__data
  participant T as tmp0
  participant H as heap cell r
  Note over S,H: boxed: both hold the same .ref r
  S->>H: holds ref r
  T->>H: tmp0 = same ref r
  T->>H: tmp0.pop(k) = Heap.setPayload r
  Note over S: self._Cache__data observes the change
```

- **Value semantics:** the only place to write the updated container back is the receiver *expression* `tmp0` — a temporary — so the object is untouched and the mutation silently lost. That is why `MethodResult.mutating` could not be wired; any design writing back through the receiver expression reproduces the bug.
- **Boxed semantics:** `tmp0` binds the *same reference value* as `self._Cache__data`. `tmp0.pop(k)` evaluates `tmp0` to `.ref r` and calls `Heap.setPayload r`. `self._Cache__data` still holds `.ref r`, so it observes the change. Nothing is written back anywhere; copying a `Val.ref` is what Python's assignment does.

Mechanical check: after the change, `grep -n 'Expr' ` over the mutation path in `Semantics.lean` should find the receiver being *evaluated* and nothing else.

### `Stmt.setIndex e i v` — `e[i] = v`

**Evaluation order, corrected.** The pseudocode below evaluates the target first. CPython does not: for `a[b] = c` it evaluates **c, then a, then b** (checked by execution, not by reading the grammar). `execStmt` follows CPython; read the sketch for the payload cases, not for the order.

```
eval e ↝ .ref r        ; anything else is not a hole any more:
                         .tuple/.str/.int ↝ .exn (.str "TypeError")
                                              (Python: "'tuple' object does not support
                                               item assignment") — a *value*, not ignorance
if the class defines __setitem__ → call it (user code wins)
else match Heap.payload r with
  | .list vs  => match seqIndex vs.length i with
                 | some k => setPayload r (.list (vs.set k v))
                 | none   => .exn (.str "IndexError")
  | .dict kvs => setPayload r (.dict (Stdlib.dictSet kvs i v))      -- insertion order
  | .tuple _  => .exn (.str "TypeError")
  | .none     => .exn (.str "TypeError")   -- unless __setitem__ resolved above
```
with `i` a slice → **landed as its own statement**, `Stmt.setSlice` (see §9 item 3). `Stdlib.dictSet` already implements CPython's replace-in-place / append-at-end rule, so key order stays observable and correct.

### `del d[k]` / `del xs[i]`

**Landed.** The constructor exists and `execStmt` implements it:

```lean
| delIndex : Expr → Expr → Stmt      -- `del e[i]`
```

- Adding a `Stmt` constructor cost 63 missing-case errors, all in `Semantics.lean` plus two `substS` matches in `Contracts.lean` and one `FuelMono` case — mechanical. Evaluation order is target then index; there is no RHS, so `setIndex`'s surprise does not arise.
- The exporter emits it for Python only. It was held back until the switchover on purpose: before containers boxed, translating `del xs[i]` would have turned a static hole into a statement that holed at run time — same behaviour, a smaller static hole count, and a hole-freedom number that improved without anything being translated. With list and dict literals allocating, `delIndex` mutates the payload in place, so the statement runs. Under any other dialect the container is a value with no identity, and `op:delete-index` stays a hole.
- Semantics mirror `setIndex`: `.dict` → `dictDel`, missing key → `KeyError`; `.list` → `dropAt`, out of range → `IndexError`; `.tuple`/non-container → `TypeError`. Both helpers already exist in `Stdlib.lean`.
- `del xs[a:b]` (`op:delete-slice`) is `Stmt.delSlice` — landed, see §9 item 3.

### `list.append`, `dict.pop`, and the rest of `MethodResult.mutating`

**Landed, and `Stdlib.lean` did not change at all** — as predicted. It already returns `.mutating result newRecv`, and the adapters `Payload.toVal`/`Payload.ofVal` are the whole interface. The precedence is the one §1 specifies: the user class first, only a miss reaches the payload. A mutating builtin whose new receiver is not a container holes (`mcall:<m>:payload-kind-changed`) rather than changing what the object is, and a keyword call to a builtin keeps the existing refusal.

The wiring in `evalExpr`'s `.mcall` case:

```
eval receiver ↝ (h₁, .val recvV)
match recvV with
| .ref r =>
    -- 1. user class method first
    match ctx.resolveMethod (h₁.get r).cls name with
    | some f => applyFunc … (self? := some (.ref r)) …
    | none   =>
      -- 2. builtin, on the payload
      match Stdlib.method ctx.dialect h₁ (payloadToVal (h₁.payload r)) name args with
      | some (h₂, .pure res)        => (h₂, res)
      | some (h₂, .mutating res nv) => (h₂.setPayload r (valToPayload nv), res)
      | none                        => (h₁, .hole s!"mcall:{name}")
| _ => (h₁, .hole s!"mcall:{name}:unboxed-receiver")
```

`payloadToVal`/`valToPayload` are the only adapters needed, because `Stdlib.method` speaks `Val.list`/`Val.dict`. Keeping that interface (rather than rewriting `Stdlib` against `Payload`) is deliberate: `Stdlib.lean` is 700 lines with its own `#eval` evidence and proofs, none about aliasing.

The `unboxed-receiver` hole is reachable — `dict.keys()` returns a `Val.list` view — and must stay a hole rather than silently mutating a copy. That is the §22 "writes by copying values back would appear to work on simple cases and be silently wrong on aliased ones" rule, applied here.

---

## 3. Aliasing, worked

```python
a = []
b = a
b.append(1)
```

| step | heap | env |
|---|---|---|
| `a = []` | `0: ⟨"list", [], [], .list [], 0⟩` | `a ↦ ref 0` |
| `b = a` | unchanged | `a ↦ ref 0`, `b ↦ ref 0` |
| `b.append(1)` | `0: ⟨"list", [], [], .list [1], 1⟩` | unchanged |

`a` is now `[1]`, because `a` and `b` are the same `Val.ref 0`. Before boxing, `b = a` copied the list and `a` stayed `[]` — a silent wrong answer that no test in the corpus reached only because `append` was unwired.

The non-aliasing case is equally load-bearing, and both fall out of the design without a special case:

```python
a = []; b = []; b.append(1)     # a stays [], because `[]` allocates twice
def f(xs): xs.append(1)         # f(a) mutates the caller's list, since args pass refs
```

---

## 4. Iteration

- `execForRef` iterates a boxed list live, re-reading its payload at each index: appending can extend the loop, deleting can shorten it. A tuple payload is immutable, so re-reading equals a snapshot. Unboxed sequences (`Val.tuple`, `Val.str`) use `execFor`; snapshot iteration remains exactly right for them.
- **Python dict loops** allocate an `Iteration.dictionaryObject` and use the ordinary `__next__` driver.

| dict change during loop | result |
|---|---|
| value replaced | iteration preserved |
| size change | `RuntimeError`; stays an error on later calls even after size is restored |
| key layout changed at unchanged size | `iterator:dict-keys-changed` (Core has no representation of CPython's dictionary slots, so cannot predict which keys are visited after deletions and insertions) |

The old `Obj.version` check rejected valid value updates; that branch in `execForRef` is now used only by other dialects.

- Explicit `iter(container)` and `container.__iter__()` allocate heap objects retaining the source reference and index. Once exhausted, an iterator stays exhausted even if the source grows. They also support `next(iterator, default)` and iteration inside suspended generator frames. Sequence-protocol and callable/sentinel iterators run user callbacks through the same fuel-bounded evaluator.
- **Cost:** an eighth clause in `FuelMono`'s simultaneous induction — live iteration is a separate recursive function, so it needs its own fuel-monotonicity case rather than riding on `execFor`'s — and one statement change, `execStmt_forIn_val`, which now carries `hbox` saying the subject is not a boxed container. Every corpus discharges `hbox` vacuously today.

---

## 5. `==` versus `is`

This part of the change is the most likely to produce false divergences. Before boxing, `Val.beq` is structural and total (`Val → Val → Bool`) and serves `==`, `!=`, `in`, dict lookup, `list.index`, `list.count`, `list.remove`; `Expr.isOp` compares `.ref`s. After boxing, two distinct list objects with equal contents have **different refs**, so a structural `Val.beq` answers `False` for `[1] == [1]` — the opposite of Python. The relation has to split in two:

```mermaid
flowchart LR
  B["old Val.beq<br/>structural, total"] --> I["Val.identical<br/>is: total, heap-free"]
  B --> E["Val.eqPy h fuel<br/>==: heap + fuel, Option Bool"]
  E --> P1["1. ref identity -> true first"]
  E --> P2["2. out of fuel = none, not false"]
  E --> P3["3. never calls user __eq__ (§9.1)"]
```

### `is` — identity

```lean
def Val.identical : Val → Val → Option Bool
  | .ref a, .ref b => some (a == b)
  | .unit,  .unit  => some true
  | _, _           => none          -- ↦ hole "is:unboxed-value-identity"
```

Total, decidable, heap-free, and *more* correct than before: `[] is []` becomes `False` (two allocations) rather than `True`.

### `==` — value equality, and it needs the heap

```lean
/-- Python `==`. Fuel-indexed because containers can be cyclic
(`a = []; a.append(a)`), heap-indexed because contents live in the heap. -/
def Val.eqPy (h : Heap) : Nat → Val → Val → Option Bool
```

1. **Reference identity short-circuits to `true` first.** CPython's behaviour (`PyObject_RichCompare`'s identity fast path for containers); it makes `a == a` terminate for the cyclic list above.
2. **Out of fuel is `none`, not `false`.** `none` becomes `EResult.outOfFuel`, keeping the "ignorance ≠ behaviour" rule. A `false` would be a manufactured divergence on deeply nested structures.
3. **It does not call user `__eq__`.** See §9 item 1 (the original text said "§8 item 1").

### The cost of the split

`Val.beq`'s signature change is the single largest mechanical cost of this design, larger than `setIndex` itself:

* `Semantics.lean`: ~12 call sites (`applyBinop` `==`/`!=`, `valIn`, `Expr.index` dict lookup, `evalExpr`'s `.dictE`, `isOp`).
* `Stdlib.lean`: `dictGet`, `dictHas`, `dictSet`, `dictDel`, `listRemove`, `listIndex`, `listCount` — 7 helpers, each gaining `(h : Heap) (fuel : Nat)` and an `Option` result. Their `#eval` evidence block (lines ~600–700) needs the extra arguments.
* Anything proved by `simp [Val.beq]` or `decide` over container values needs re-proving.

A cheaper variant was considered and rejected: keep `Val.beq` structural and make `==` on two `.ref`s dispatch to a *separate* container comparison. Rejected because `Val.beq` also compares dict *keys*, and a key can be a tuple containing a ref — so the heap has to reach every level anyway, and a two-relation design would differ from itself at depth 2.

### Dict keys become correct in one respect

`d[[1]] = 1` used to "work". After boxing, a `.ref` to a `list`-payload object as a key is `TypeError: unhashable type: 'list'` — checkable from the payload, and a value rather than a hole. Keys that are objects with user `__eq__` remain refused (§8).

---

## 6. Heap growth, and a lemma the refinement layer wants anyway

Every container literal allocates, and `Heap` is an append-only `List Obj` that is never collected.

* **Performance.** `Heap.setField`/`setPayload` are `mapIdx` — O(n) per write, so a loop doing `xs.append` n times is O(n²). Acceptable: the oracle runs small cases and the interpreter is a specification, not a runtime. To be stated in the ledger.
* **Proofs.** Refinement theorems pinned the exact final heap; once a loop allocates, that is fragile. The right shape is a monotonicity lemma:

```lean
/-- Evaluation only ever extends the heap: `h` is a prefix of the result heap. -/
theorem evalExpr_heap_mono (ctx) (k h ρ e) : h <:+: (evalExpr ctx k h ρ e).1
```

with refinement statements quantified over "any heap extending `h₀`". The layer wants this independently of boxing — `Expr.alloc` already extends the heap — so it is migration cost that buys something.

---

## 6b. The switchover, attempted and priced

Making `.listE`/`.dictE` allocate was tried end to end and reverted. It is smaller than this document expected in one way and blocked in exactly the way it predicts in another.

**Needs not written down earlier.**

1. **Boxing must be dialect-gated.** A C aggregate initializer is a value — `int a[] = {7,8,9}` has no identity to share, and `Dialect.fieldsOnDicts` reads it by field name. Boxing unconditionally makes C wrong in the commit that makes Python right; the C tests in `Semantics.lean` caught this immediately.
2. **Splatting has to look through the box.** `*xs` and `**kw` inspect `Val.iterable` and `strKeyed` structurally, which silently stop seeing a container once it is a `Val.ref`. A `Val.unbox` view fixes it, and `FuelMono`'s two splat cases follow.
3. **An attribute read on a boxed container must hole.** `{'a': 1}.a` is an `AttributeError` in Python and was a hole before the switchover; afterwards the receiver IS an object, so the missing field falls through to the `unit` fallback (docs/languages.md §13) — a silent wrong answer introduced in the commit that removes several. Holing it restores the old behaviour with a sharper label.
4. **`Expr.index` must unbox as well** (found by the first aliasing test failing): `xs[0]` reads through a `Val.ref` after the switchover and holes without it.

**What blocked it, measured rather than estimated: 163 errors across 34 files, all but one in generated `SpecsGen` specs** (`Cachetools` plus 33 `V8Base` parts). The single cause is item 3. `applyFunc_ret_field_self` and its documented twin claim "an accessor returns the field it names" for every receiver, and a boxed container is now a receiver that answers a hole instead. Excluding it is one hypothesis — `hbox : ∀ o, h.get r = some o → o.payload = .none` — and two lines of proof. Every *generated* spec using those lemmas then has to carry the same conjunct in its `MRefines` domain, which means changing `scripts/synth_specs.py` and regenerating, i.e. re-stating what those theorems claim. That is the "cannot be sliced into a piece that leaves the corpora verifying" this document warns about, from the other direction. The remaining work is not semantics — all of it compiles and agrees with CPython — it is regenerating 163 specifications under a changed domain.

**Resolved: 163 became 3, by gating item 3 on the dialect.** The first attempt priced this at 163 errors across 34 files and concluded it needed the V8 corpus, which this repository does not have. That conclusion was wrong, and the reason is worth keeping: 33 of the 34 files are `SpecsGen/V8Base/Part*`, and **V8Base is `.cLike`**. Only Python boxes, so no `.cLike` corpus can ever hold a payload, so no `.cLike` spec needs to say that it does not. Making the container-attribute hole conditional on the dialect drops all 120 `V8Base` uses of the accessor lemma out of the cascade — the lemma's obligation becomes `ctx.dialect = .python → ...`, whose default tactic discharges it for them outright. What was left: three `Cachetools` specs, which now carry the conjunct explicitly (and `scripts/synth_specs.py` emits it, so a regeneration stays in agreement), and one `CallingConvention` proof needing `Heap.alloc` unfolded.

```mermaid
flowchart LR
  A["163 errors / 34 files<br/>(Cachetools + 33 V8Base parts)"] -->|"gate hole on dialect:<br/>V8Base is .cLike"| B["3 Cachetools specs<br/>+ 1 CallingConvention proof"]
```

## 6c. What the switchover did to the corpus: nothing measurable, and that is the result

The oracle was re-run on `cachetools` immediately after the switchover, against CPython, same corpus and same command as the tracked baseline:

    209/209 agree, 0 divergences, 256 INCONCLUSIVE

`conformance.json` came back **byte-identical to the committed file** — git reports the working tree clean after the run. Two things follow:

- **No regression, in the strongest available form.** Boxing every Python list and dict literal, rerouting `==` through the heap, unboxing at four call sites and changing what `for` iterates did not move a single compared case.
- **No improvement either, because containers were never this corpus's limit.** The inconclusive cases are `call:set`, `call:type`, `mcall:warnings.warn`, `expr:genExp` — unmodelled builtins and generator expressions, not one a container-identity case. The aliasing that now works (§6b) is real and checked against CPython; `cachetools` does not exercise it in any case the oracle can reach.

This is the lesson `README.md` states as "coverage, not agreement, is the limit", from a new direction: a capability can be genuinely added, verified against the runtime, and leave every headline number where it was. A migration judged by whether the number moved would have been abandoned at step 1 — and one that *claimed* the number moved would have been wrong.

## 7. Migration cost, measured

Counts taken from this repository, not estimated.

### `Autoform/Refine.lean` — 2,110 lines, 115 theorems

| | count | why |
|---|--:|---|
| theorems whose statement or proof mentions a container constructor or iteration | **3** | `execStmt_forIn_val`, `total_run`, `total_refines` |
| theorems in the `PureE` fragment (fuel independence, heap inertness) | 3 | **unaffected** |
| `evalSimp` mechanical lemmas (`evalExpr_*`, `execStmt_*`, `evalList_*`, `applyFunc_*`) | ~40 | **unaffected** |

The "~74 theorems" figure overstates the cost. `PureE` (`Refine.lean:487`) is `lit | name | fnref | unop | binop | cond` — it never admitted `listE`, `dictE` or `index`. So `evalExpr_pure_fuel_indep`, `evalExpr_pure_fuel_mono` and `evalExpr_pure_heap_inert` — the three load-bearing structural theorems, and the expensive ones — are about a fragment that does not allocate and survive verbatim. Likewise every `evalSimp` lemma: none covers a container constructor, so none asserts "the heap is unchanged" about an expression that would start allocating.

The real work is concentrated:

* **`total_run` (lines 1895–1993).** A ~100-line explicit evaluation mentioning `Val.list (ys.map Val.int)` in 12 places; it must allocate the list into the heap and thread `Val.ref`. The single largest proof rewrite, and one proof.
* **`total_refines`** (its corollary) and **`execStmt_forIn_val`** — statement changes following §4's iterator change.
* **~25 call sites** across `Semantics.lean` and `Stdlib.lean` for the `Val.beq` split (§5), mostly mechanical.

Compare `STRATEGY.md` §22's estimate for `nonlocal` writes ("would require re-repairing the 74-theorem refinement layer"): boxing containers is materially cheaper, because `Env` is untouched. Every scope stays a value; only the heap grows.

### `Autoform/Generated/*.lean`

38 sites mention `setIndex`/`listE`/`dictE` — **count the tracked renders only**. Measuring `Autoform/Generated/*.lean` on a working tree gives 15,068 across 15 files, because most of that directory is untracked local build products (the same ones that make `check_render` exit 3 on a dev checkout). `git ls-files 'Autoform/Generated/*.lean' | xargs grep` is the measurement this figure means. **None need regeneration.** The AST is unchanged; only its meaning changes. This is the deep-embedding payoff: a semantics change that re-verifies six corpora without re-running Joern.

### `Autoform/Ledger.lean`, `Demo.lean`

| change | labels |
|---|---|
| New hole labels to register | `setIndex:slice`, `op:delete-slice`, `mcall:<name>:unboxed-receiver`, `is:unboxed-value-identity` |
| Removed | `setIndex:immutable-containers`, `op:delete-index` |

The verifiable-core numbers will move in both directions and should be reported as a before/after pair, not a single number (§17).

---

## 8. What breaks in `scripts/differential.py`

The encoder is where boxing costs the most: it encoded containers *by value*, now wrong in a way that would show up as divergences.

| # | item | change needed |
|---|---|---|
| 1 | `Encoder.enc` (`differential.py:96–113`) | Route `list`/`dict` through `alloc`, returning `("ref", …)`, memoised on `id` (the memo already exists for objects). Not optional: `f(x, x)` with a shared Python list used to encode two equal copies; after boxing Core sees two *different* refs and disagrees with itself. **Python-side aliasing must be reproduced ref-for-ref.** |
| 2 | `lean_heap` (`differential.py:186`) | Every emitted `Obj` literal gains `payload` and `version` fields, so every heap literal in every generated case changes. |
| 3 | `same()` (`differential.py:275`) | Must dereference. It compared list/tuple/dict structurally by position. Comparing *ref numbers* would compare an allocator artefact, so expand both sides into a canonical value tree, with a cycle guard, and compare *identity-sharing patterns*: "the value at argument 0 and the value at argument 1 are the same object" is the observable fact, `ref 3` is not. Requires the runner to print `(heap, result)` rather than just an `EResult`, and the `Repr` parser (`differential.py:230–270`) to learn `Obj`: the largest harness change in this document. |
| 4 | `base` arithmetic (`differential.py:720`, §25) | More load-bearing: every container literal in a case now consumes a heap slot, so the receiver base offset must count containers as well as objects. §25's fault-injection test — running with `base - 1` and checking the harness reports `harness:receiver-alias` rather than a false agreement — must be re-run, not assumed to hold. |
| 5 | `enc_result`'s `result-allocates-fresh-object` refusal | Will over-fire. A function returning a fresh *list* used to encode by value; after boxing it is a fresh object and the case is refused. Left alone this is a **coverage regression**, landing in the same commit that fixes `skip_self_not_object`, so the two must be reported separately or the net number hides both. Fix: relax the refusal for freshly allocated *containers* whose contents are all comparable; keep it for fresh class instances, whose identity has no counterpart on the Core side. |
| 6 | `skip_self_not_object` (1,361) | Largely goes away: a `dict`/`tuple`-subclass receiver is now one `Obj` with a class *and* a payload, which is what §1 was designed for. |
| 7 | Floats | Independent of this document — see `Autoform/Lang/Core/Float.lean` for the encoder change (`Val.float (Fl.ofBits …)`, no decimal formatting anywhere). |

---

## 9. Where faithfulness is impossible — these stay holes

Stated explicitly so they are not rediscovered as divergences.

1. **`==` on objects with a user-defined `__eq__`/`__hash__`.** §27's boundary; boxing does *not* move it. `Val.eqPy` compares structurally; CPython dispatches to user code. The 27 cases `differential.py` refuses under `unencodable_reasons` stay refused. Boxing makes a fix possible — `eqPy` could re-enter `evalExpr` to call `__eq__` — but that makes equality mutually recursive with evaluation (it can raise, loop, mutate the heap), a second design of comparable size. Out of scope; until then the cases stay refused.
2. **`is` / `id` on unboxed values** (`int`, `str`, `bool`, `float`, `tuple`). CPython interns small integers and some strings; none of it is specified. Hole `is:unboxed-value-identity`.
3. **Slices — landed, and no longer in this list.** `Expr.slice`, `Stmt.setSlice` and `Stmt.delSlice`, with `Stdlib.sliceBounds` reproducing CPython's `slice.indices` normalisation (negative bounds count from the end, both clamp, a negative step flips the defaults, a zero step is `ValueError`) and `Stdlib.listSetSlice` its two assignment rules — a unit step replaces the range whatever the RHS length, an extended step demands equal lengths.
   - The tri-state bound this item asked for is NOT a new `Option` type: an omitted bound is `.lit .unit`, because that is what Python means by it — `xs[None:2]` *is* `xs[:2]`, `slice(None, 2, None)`.
   - A slice read allocates a fresh list (a slice is a copy, the whole reason `xs[:]` is an idiom), gated on the dialect like every other allocation. Twenty `#guard`s in `Semantics.lean` carry CPython's answers.
   - Not verifiable without the frontend running: whether pysrc2cpg spells an omitted bound as a `None` literal or by omitting the child. The exporter accepts the former and holes (`op:slice-shape`) on any child count other than three, so the failure mode of a wrong guess is a hole, not a wrong answer.
4. **Anything observing deallocation**: `weakref`, `__del__`, refcount-driven finalisation. The heap is append-only and never collects. `cachetools` uses `functools` machinery that touches weakrefs; those functions must remain holes rather than being modelled against a heap that never frees.
5. **`sys.getsizeof`, `id()` as a number, memory addresses.** Allocator artefacts.
6. **Concurrent mutation / thread safety.** Core has one thread; `cachetools`' locks already encode as unrepresentable and should stay that way.
7. **Dict *iteration order* after delete-then-reinsert is faithful, not a hole.** CPython 3.7+ guarantees insertion order, a deleted key reinserted goes to the end, and `Stdlib.dictSet`'s replace-in-place/append-at-end rule plus `dictDel` reproduce exactly that. What is *not* faithful is `popitem` on a dict that has had deletions in a specific pattern where CPython's compact-array layout leaks through — no known case in the corpus, but it is an assumption, not a theorem.

---

## 10. Suggested landing order

Each step is independently checkable, which matters because the oracle numbers move at step 4 and must not be attributed to step 1.

```mermaid
flowchart LR
  S1["1. Payload/version on Obj<br/>inert"] --> S2["2. Val.beq to<br/>Val.identical + Val.eqPy"]
  S2 --> S3["3. literals allocate;<br/>index, valIn, iteration via refs"]
  S3 --> S4["4. setIndex, delIndex,<br/>mutating wiring"]
  S4 --> S5["5. differential.py<br/>encoder + comparison"]
```

1. `Payload`/`version` on `Obj`, `Heap.payload`/`setPayload`, no behaviour change yet (nothing constructs a payload). Refine.lean untouched; all corpora re-verify.
2. `Val.beq` → `Val.identical` + `Val.eqPy` (§5), still on unboxed containers. The mechanical `Option`/heap/fuel plumbing, separable from boxing. Corpora re-verify; oracle numbers unchanged.
3. Container literals allocate; `Expr.index`, `valIn`, iteration read through refs (§4). `total_run` rewritten. **Oracle numbers change here for reasons 8.1–8.5.**
4. `setIndex`, `delIndex`, and the `MethodResult.mutating` wiring (§2). The holes close.
5. `differential.py` encoder and comparison (§8), including re-running §25's `base - 1` fault injection.

Step 3 is the one that can regress the conformance number while being correct. Report before/after per step rather than a single delta, as §17 requires.

**In the event** the order was 1, the `is` half of 2, 3 (`setIndex`/`delIndex`/mutating, inert), 4 (iteration, inert), then the switchover — and the `==` half of 2 turned out to have been landed already. Every inert step was verified on a hand-built heap before anything could reach it, which made the switchover's diff small enough to read.

## 11. How to extend

### Adding a container method

`Stdlib.method` speaks `Val.list`/`Val.dict`/`Val.tuple` and returns either `.pure result` or `.mutating result newReceiver`. It does not know about boxes, and should not learn: the adapters `Payload.toVal` and `Payload.ofVal` in `Syntax.lean` are the whole interface, and `.mcall`'s payload branch in `Semantics.lean` is the only place that uses them. A new method is:

1. a case in `Stdlib.methodCore`, returning `.mutating` iff it changes the receiver, with the new receiver as a container `Val` of the **same** kind — a `.list` in, a `.list` out. `Payload.ofVal` refuses anything else (`mcall:<m>:payload-kind-changed`), because writing back a different kind would change what the object *is*;
2. nothing in `.mcall`, `FuelMono` or the adapters — they are generic over the method;
3. a `#guard` beside `mcallOn` in `Semantics.lean` with CPython's answer, and, if the method is reachable from a corpus, a differential case.

The precedence is fixed and is Python's: the user class first, only a miss reaches the payload, so a `dict` subclass overriding `pop` keeps winning. A method that needs keyword arguments still holes (`keyword-to-builtin`); `Stdlib.method` has no keyword convention and silently dropping keywords is a bug this project has already fixed once.

### Adding a dialect whose containers are reference types

JavaScript is the live case (`docs/typed-numerics.md`: the `indexSnapshot` xfail). There are exactly **two gates**, both in `Semantics.lean`, both currently `ctx.dialect == .python`:

* the allocation in `.listE`/`.dictE` — admit the dialect and its literals become `Val.ref`s with a payload;
* the container-attribute rule in `.field` — admit it there too, or `arr.foo` on a boxed array falls through to the `unit` fallback and the dialect gains a silent wrong answer in the same change that gives it identity (item 3 of §6b).

Three things that are not gates:

* `Val.unbox` is already dialect-independent, so splatting and indexing work unchanged.
* Every accessor theorem in `SpecsGen/Basis.lean` carries `hbox : ctx.dialect = .python → …`, whose default tactic discharges it for any dialect that does not box; admitting a new one moves that obligation onto that dialect's specs.
* `Stdlib.methodCore` returns `none` for `.javascript`, so the container methods need their own semantics — `push` returns the new **length**, not `None`, and routing it to Python's `append` because the shapes match would be wrong.

Measure the oracle before and after, per §17.
