import Autoform.Lang.Core.Semantics

/-!
# General fuel monotonicity for the Core interpreter

For all seven mutually recursive interpreter functions, increasing fuel preserves
any result that is not `outOfFuel`, including its heap and statement-local environment.
The proof is one induction over the simultaneous `FuelStep` statement.

`tryFinally` propagates interpreter holes and exhausted fuel without running the
finalizer on a partial execution. Finalizers still run for every language-level exit,
and may replace a pending return, exception, break or continue. This distinction
removes the old fuel-monotonicity counterexample.

The `_all` entry points cover all statement constructors without a syntactic
restriction. Older entry points retain their `TFFreeCtx`/`tfFreeS` arguments so
previously generated proofs still elaborate; those premises are no longer needed
by the checked induction. The predicates retain their original syntactic meaning.
-/

namespace Autoform.Core

/-- Legacy predicate: this statement contains no `tryFinally`.
The unrestricted `_all` theorems no longer require it. -/
def tfFreeS : Stmt → Bool
  | .tryFinally _ _  => false
  | .seq a b         => tfFreeS a && tfFreeS b
  | .ifte _ t e      => tfFreeS t && tfFreeS e
  | .loop _ b        => tfFreeS b
  | .breakBlock b    => tfFreeS b
  | .forIn _ _ b     => tfFreeS b
  | .tryCatch b _ hd => tfFreeS b && tfFreeS hd
  | _                => true

private theorem iterationMethod_tfFree {cls name : String} {fn : Func}
    (h : Iteration.resolveMethod cls name = some fn) : tfFreeS fn.body = true := by
  unfold Iteration.resolveMethod at h
  split at h
  · unfold Iteration.consumerBody at h
    repeat' split at h
    all_goals cases h <;> rfl
  · repeat' split at h
    all_goals cases h <;> rfl

/-- A context every one of whose *reachable* function bodies is `tryFinally`-free.

Stated in terms of the two resolution functions rather than of `ctx.table` because those
are exactly the two ways the interpreter can reach a function body; `tfFree_of_table`
below derives it from the simpler table-wide condition. -/
def TFFreeCtx (ctx : Ctx) : Prop :=
  (∀ n fn, ctx.resolve n = some fn → tfFreeS fn.body = true) ∧
  (∀ c m fn, ctx.resolveMethod c m = some fn → tfFreeS fn.body = true)


/-- Structural coverage witness used by the simultaneous induction. Every current
statement constructor is covered, including finalizers. The older `tfFreeS` predicate
remains available for previously generated proofs that explicitly mention it. -/
private def controlCovered : Stmt → Bool
  | .tryFinally a b | .seq a b => controlCovered a && controlCovered b
  | .ifte _ a b => controlCovered a && controlCovered b
  | .loop _ b | .breakBlock b | .forIn _ _ b => controlCovered b
  | .tryCatch a _ b => controlCovered a && controlCovered b
  | _ => true

private theorem controlCovered_all (s : Stmt) : controlCovered s = true := by
  induction s <;> simp_all [controlCovered]

private def CoveredCtx (ctx : Ctx) : Prop :=
  (∀ n fn, ctx.resolve n = some fn → controlCovered fn.body = true) ∧
  (∀ c m fn, ctx.resolveMethod c m = some fn → controlCovered fn.body = true)

private theorem coveredCtx_all (ctx : Ctx) : CoveredCtx ctx :=
  ⟨fun _ fn _ => controlCovered_all fn.body, fun _ _ fn _ => controlCovered_all fn.body⟩

/-- Both spellings a constructor lookup tries (`__init__`, then Java's `<init>`) are
`resolveMethod` lookups, so the second conjunct covers whatever `resolveCtor` finds. -/
private theorem resolveCtor_covered {ctx : Ctx} (hctx : CoveredCtx ctx) {cls : String}
    {fn : Func} (h : ctx.resolveCtor cls = some fn) : controlCovered fn.body = true := by
  unfold Ctx.resolveCtor at h
  split at h
  · next f hf => cases h; exact hctx.2 _ _ _ hf
  · exact hctx.2 _ _ _ h

/-- The eight-way simultaneous statement, at a fixed fuel `k`. -/
private def FuelStep (k : Nat) : Prop :=
  (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (e : Expr) (h' : Heap)
        (r : EResult),
      evalExpr ctx k h ρ e = (h', r) → r ≠ .outOfFuel →
      evalExpr ctx (k+1) h ρ e = (h', r))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (fn : Func), controlCovered fn.body = true →
        ∀ (s : Option Val) (vs : List Val) (kws : List (String × Val))
          (h' : Heap) (r : EResult),
      applyFunc ctx k h fn s vs kws = (h', r) → r ≠ .outOfFuel →
      applyFunc ctx (k+1) h fn s vs kws = (h', r))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (fn : Func), controlCovered fn.body = true →
        ∀ (cap : List (String × Val)) (vs : List Val) (kws : List (String × Val))
          (h' : Heap) (r : EResult),
      applyClosure ctx k h fn cap vs kws = (h', r) → r ≠ .outOfFuel →
      applyClosure ctx (k+1) h fn cap vs kws = (h', r))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (es : List Expr) (h' : Heap)
        (r : Sum EResult (List Val × List (String × Val))),
      evalList ctx k h ρ es = (h', r) → r ≠ .inl .outOfFuel →
      evalList ctx (k+1) h ρ es = (h', r))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (ps : List (Expr × Expr))
        (h' : Heap) (r : Sum EResult (List (Val × Val))),
      evalPairs ctx k h ρ ps = (h', r) → r ≠ .inl .outOfFuel →
      evalPairs ctx (k+1) h ρ ps = (h', r))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (s : Stmt),
        controlCovered s = true → ∀ (h' : Heap) (c : Ctl),
      execStmt ctx k h ρ s = (h', c) → c ≠ .outOfFuel →
      execStmt ctx (k+1) h ρ s = (h', c))
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (x : String) (vs : List Val)
        (body : Stmt), controlCovered body = true → ∀ (h' : Heap) (c : Ctl),
      execFor ctx k h ρ x vs body = (h', c) → c ≠ .outOfFuel →
      execFor ctx (k+1) h ρ x vs body = (h', c))
  -- Boxed containers §4: live iteration is a separate recursive function, so it needs
  -- its own clause here rather than riding on `execFor`'s.
  ∧ (∀ (ctx : Ctx), CoveredCtx ctx → ∀ (h : Heap) (ρ : Env) (x : String) (r : Ref)
        (i ver : Nat) (body : Stmt), controlCovered body = true → ∀ (h' : Heap) (c : Ctl),
      execForRef ctx k h ρ x r i ver body = (h', c) → c ≠ .outOfFuel →
      execForRef ctx (k+1) h ρ x r i ver body = (h', c))

/-- A truth test preserves every completed result when its function applications do. -/
private theorem evalTruthWith_step {ctx : Ctx} {h : Heap} {v : Val}
    {small large : Func → Val → Heap × EResult} {h' : Heap} {r : EResult}
    (step : ∀ cls method fn self h₂ result,
      ctx.resolveMethod cls method = some fn → small fn self = (h₂, result) →
      result ≠ .outOfFuel → large fn self = (h₂, result))
    (hy : evalTruthWith ctx h v small = (h', r)) (hne : r ≠ .outOfFuel) :
    evalTruthWith ctx h v large = (h', r) := by
  unfold evalTruthWith at hy ⊢
  split at hy <;> rename_i hs <;> simp only [hs, if_pos, if_neg]
  · cases ht : builtinDunderTarget ctx h "<python-bool>" [v] with
    | none => rw [ht] at hy; exact hy
    | some target =>
      obtain ⟨self, cls, method⟩ := target
      rw [ht] at hy
      dsimp only at hy ⊢
      cases hm : ctx.resolveMethod cls method with
      | none => rw [hm] at hy; exact hy
      | some fn =>
        rw [hm] at hy
        dsimp only at hy ⊢
        rcases hs : small fn self with ⟨h₂, result⟩
        rw [hs] at hy
        cases result <;> first
          | (cases hy; exact absurd rfl hne)
          | (rw [step _ _ _ _ _ _ hm hs (by simp)]; exact hy)
  · exact hy

-- One declaration carries the whole eight-way induction; the iteration protocol's
-- `__iter__` / `__next__` / sequence-protocol branches in `forIn` pushed it past the
-- default budget.
set_option maxHeartbeats 1000000 in
private theorem fuelStep : ∀ k, FuelStep k := by
  intro k
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        (rename_i hy hne
         simp only [evalExpr, applyFunc, applyClosure, evalList, evalPairs, execStmt,
           execFor, execForRef] at hy
         cases hy
         exact absurd rfl hne)
  | succ k ih =>
      obtain ⟨ihE, ihF, ihC, ihL, ihP, ihS, ihR, ihRef⟩ := ih
      have ihT : ∀ (ctx : Ctx), CoveredCtx ctx → ∀ h v h' r,
          evalTruthWith ctx h v (fun fn self => applyFunc ctx k h fn (some self) [] []) = (h', r) →
          r ≠ .outOfFuel →
          evalTruthWith ctx h v (fun fn self => applyFunc ctx (k+1) h fn (some self) [] []) = (h', r) := by
        intro ctx hctx h v h' r hy hne
        exact evalTruthWith_step (fun cls method fn self h₂ result hm hs hn =>
          ihF ctx hctx h fn (hctx.2 cls method fn hm) (some self) [] [] h₂ result hs hn) hy hne
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ctx hctx h ρ e h' r hy hne
        cases e with
        | lit l => cases l <;> exact hy
        | name x => exact hy
        | fnref f => exact hy
        | closure f => exact hy
        | classClosure c => exact hy
        | hole l => exact hy
        | starred a => exact hy
        | kwargE k a => exact hy
        | dstarred a => exact hy
        | unop op a =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | outOfFuel => cases hy; exact absurd rfl hne
            | exn ex => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                split at hy <;> rename_i hs <;> simp only [hs, if_pos, if_neg]
                ·
                  rcases hT : evalTruthWith ctx h₁ v (fun fn self => applyFunc ctx k h₁ fn (some self) [] []) with ⟨ht, rt⟩
                  rw [hT] at hy
                  cases rt with
                  | outOfFuel => cases hy; exact absurd rfl hne
                  | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                  | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                  | val test =>
                      rw [ihT _ hctx _ _ _ _ hT (by simp)]
                      dsimp only at hy ⊢
                      exact hy
                · exact hy
        -- `003-box-address-taken-locals`: same shape as `unop` -- one recursive
        -- `evalExpr` call, then a fuel-free follow-up (`Heap.alloc` here, `applyUnop`
        -- there) with no further recursion to induct on.
        | boxNew a =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `006-reduce-remaining-holes`, Story 5: `Expr.boxFields` reuses `evalPairs`
        -- verbatim (each key an `Expr`, always a string literal at every site the
        -- exporter emits) -- same shape as `dictE` exactly, `ihP` already proves it.
        -- The key-extraction fold after `evalPairs` returns is fuel-free, so once
        -- `ihP` shows the SAME `(h₁, pairs)` at fuel `k+1`, the rest is identical on
        -- both sides and `exact hy` (already unified by the rewrite) closes it.
        | boxFields kvs =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalPairs ctx k h ρ kvs with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inr pairs => rw [ihP _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihP _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `010-reach-90pct-hole-free`: `Expr.boxArray` -- same shape as `boxNew`,
        -- one recursive `evalExpr` call (for the length) with no further recursion;
        -- `List.range`/`Heap.alloc` afterwards are fuel-free, exactly like
        -- `Heap.alloc` after `boxNew`'s own single `evalExpr` call.
        | boxArray a =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `006-reduce-remaining-holes`, Story 5: `&a[i]` -- same shape as `index`,
        -- two sequential `evalExpr` calls with no further recursion afterwards.
        | irefIndex a i =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                -- Unlike `index`, this match discriminates on `x`'s OWN shape (only
                -- `.ref` recurses further) before recursing again, so `x` needs its
                -- own case split first.
                cases x
                case ref r =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ i with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                -- `011-reach-80pct-structural-rework` US1: the interior-pointer base arm.
                case iref r sel =>
                    cases sel with
                    | idx j =>
                        dsimp only at hy ⊢
                        rcases hB : evalExpr ctx k h₁ ρ i with ⟨h₂, r₂⟩
                        rw [hB] at hy
                        cases r₂ <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                    | fld f => dsimp only at hy ⊢; exact hy
                all_goals (dsimp only at hy ⊢; exact hy)
        -- `006-reduce-remaining-holes`, Story 5: `&s.f` -- same shape as `field`/
        -- `boxNew`, one recursive `evalExpr` call with no further recursion.
        | irefField a f =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `006-reduce-remaining-holes`, Story 5: `*p` -- same shape as `field`.
        | derefIref a =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `009-reduce-remaining-holes-4`: `strByte a b` -- same shape as `irefIndex`:
        -- discriminates on `a`'s own VALUE (only `.str` recurses into evaluating `b`)
        -- before any further recursion, and the eventual byte-lookup is fuel-free.
        | strByte a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases x
                case str s =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                all_goals (dsimp only at hy ⊢; exact hy)
        -- `009-reduce-remaining-holes-4`: `strFrom a b` -- identical shape to
        -- `strByte` just above (same discrimination, same fuel-free tail).
        | strFrom a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases x
                case str s =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                all_goals (dsimp only at hy ⊢; exact hy)
        -- `011-reach-80pct-structural-rework` W2: `tagElem a s` -- one recursive call, then a
        -- fuel-free heap update (the `boxNew` shape).
        | tagElem a s =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        -- `011-reach-80pct-structural-rework` W2: `ptrAdd a b s` -- two sequential `evalExpr`
        -- calls (both kept only on a value) followed by a fuel-free pure step.
        | ptrAdd a b s =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
        -- `011-reach-80pct-structural-rework` W2: `ptrDiff a b s` -- two sequential `evalExpr`
        -- calls (both kept only on a value) followed by a fuel-free pure step.
        | ptrDiff a b s =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
        -- `011-reach-80pct-structural-rework` W2: `ptrCmp op a b s` -- two sequential `evalExpr`
        -- calls (both kept only on a value) followed by a fuel-free pure step.
        | ptrCmp op a b s =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
        | binop op a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                by_cases hlog : (op == "&&" || op == "||") = true
                · rw [if_pos hlog] at hy ⊢
                  rcases hT : evalTruthWith ctx h₁ x (fun fn self => applyFunc ctx k h₁ fn (some self) [] []) with ⟨ht, rt⟩
                  rw [hT] at hy
                  cases rt with
                  | outOfFuel => cases hy; exact absurd rfl hne
                  | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                  | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                  | val test =>
                      rw [ihT _ hctx _ _ _ _ hT (by simp)]
                      dsimp only at hy ⊢
                      split at hy <;> rename_i hs <;> simp only [hs, if_pos, if_neg]
                      · exact hy
                      · rcases hB : evalExpr ctx k ht ρ b with ⟨h₂, r₂⟩
                        rw [hB] at hy
                        cases r₂ <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                · rw [if_neg hlog] at hy ⊢
                  rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                  rw [hB] at hy
                  cases r₂ with
                  | exn v => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                  | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                  | outOfFuel => cases hy; exact absurd rfl hne
                  | val y =>
                      rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                      dsimp only at hy ⊢
                      -- The heap path may now RUN a dunder (`cmpDunderTarget`): one
                      -- `applyFunc` whose result is post-processed, so it is not in
                      -- tail position and the IH rewrites it in place.
                      by_cases hnh : binopNeedsHeap op x y = true
                      · rw [if_pos hnh] at hy ⊢
                        cases hct : cmpDunderTarget ctx h₂ op x with
                        | none => rw [hct] at hy; exact hy
                        | some t =>
                            rw [hct] at hy
                            obtain ⟨r, cls, m, neg⟩ := t
                            dsimp only at hy ⊢
                            cases hrm : Ctx.resolveMethod ctx cls m with
                            | none => rw [hrm] at hy; exact hy
                            | some fn =>
                                rw [hrm] at hy
                                dsimp only at hy ⊢
                                rcases hF : applyFunc ctx k h₂ fn (some (.ref r)) [y] []
                                  with ⟨h₃, r₃⟩
                                rw [hF] at hy
                                cases r₃ with
                                | outOfFuel => cases hy; exact absurd rfl hne
                                | exn ex => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                                | hole l => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                                | val v =>
                                    rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]
                                    dsimp only at hy ⊢
                                    split at hy <;> rename_i hs <;> simp only [hs, if_pos, if_neg]
                                    ·
                                      rcases hT : evalTruthWith ctx h₃ v (fun fn self => applyFunc ctx k h₃ fn (some self) [] []) with ⟨ht, rt⟩
                                      rw [hT] at hy
                                      cases rt with
                                      | outOfFuel => cases hy; exact absurd rfl hne
                                      | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                                      | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                                      | val test =>
                                          rw [ihT _ hctx _ _ _ _ hT (by simp)]
                                          dsimp only at hy ⊢
                                          exact hy
                                    · exact hy
                      · rw [if_neg hnh] at hy ⊢; exact hy
        | cond c t el =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ c with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hT : evalTruthWith ctx h₁ v (fun fn self => applyFunc ctx k h₁ fn (some self) [] []) with ⟨ht, rt⟩
                rw [hT] at hy
                cases rt with
                | outOfFuel => cases hy; exact absurd rfl hne
                | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | val test =>
                    rw [ihT _ hctx _ _ _ _ hT (by simp)]
                    dsimp only at hy ⊢
                    by_cases hv : test.truthy = true
                    · rw [if_pos hv] at hy ⊢; exact ihE _ hctx _ _ _ _ _ hy hne
                    · rw [if_neg hv] at hy ⊢; exact ihE _ hctx _ _ _ _ _ hy hne
        | isOp neg a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
        | inOp neg a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val c =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    dsimp only at hy ⊢
                    -- `__contains__` on an ordinary instance is the one recursive branch;
                    -- the structural `valIn` path is fuel-free.
                    cases hd : ctx.dunderOn h₂ c "__contains__" with
                    | none => rw [hd] at hy; exact hy
                    | some rf =>
                        obtain ⟨r, fn⟩ := rf
                        rw [hd] at hy
                        dsimp only at hy ⊢
                        obtain ⟨cls, hrm⟩ := Ctx.dunderOn_resolves hd
                        rcases hF : applyFunc ctx k h₂ fn (some (.ref r)) [x] [] with ⟨h₃, r₃⟩
                        rw [hF] at hy
                        cases r₃ with
                        | outOfFuel => cases hy; exact absurd rfl hne
                        | exn ex => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                        | hole l => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                        | val rv =>
                            rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]
                            dsimp only at hy ⊢
                            rcases hT : evalTruthWith ctx h₃ rv (fun fn self => applyFunc ctx k h₃ fn (some self) [] []) with ⟨ht, rt⟩
                            rw [hT] at hy
                            cases rt with
                            | outOfFuel => cases hy; exact absurd rfl hne
                            | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                            | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                            | val test =>
                                rw [ihT _ hctx _ _ _ _ hT (by simp)]
                                dsimp only at hy ⊢
                                exact hy
        | index a b =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val x =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val kv =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    dsimp only at hy ⊢
                    -- `__getitem__` on an ordinary instance: the result IS the call.
                    cases hd : ctx.dunderOn h₂ x "__getitem__" with
                    | none => rw [hd] at hy; exact hy
                    | some rf =>
                        obtain ⟨r, fn⟩ := rf
                        rw [hd] at hy
                        dsimp only at hy ⊢
                        obtain ⟨cls, hrm⟩ := Ctx.dunderOn_resolves hd
                        exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
        -- `xs[lo:hi:st]`: four sub-expressions in CPython's order, then a fuel-free
        -- payload computation. Same shape as `index`, two levels deeper.
        | slice a lo hi st =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val c =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ lo with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val lv =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    dsimp only at hy ⊢
                    rcases hC : evalExpr ctx k h₂ ρ hi with ⟨h₃, r₃⟩
                    rw [hC] at hy
                    cases r₃ with
                    | exn v => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                    | hole l => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                    | outOfFuel => cases hy; exact absurd rfl hne
                    | val hv =>
                        rw [ihE _ hctx _ _ _ _ _ hC (by simp)]
                        dsimp only at hy ⊢
                        rcases hD : evalExpr ctx k h₃ ρ st with ⟨h₄, r₄⟩
                        rw [hD] at hy
                        cases r₄ <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihE _ hctx _ _ _ _ _ hD (by simp)]; exact hy)
        | field a f =>
            -- A `@property` read is a CALL (`Program.properties`), so this case recurses
            -- now. Every other outcome is still fuel-free and closes by `exact hy`; only
            -- the property branch needs an induction hypothesis. `cases hx :` substitutes
            -- into the goal, so each equation is rewritten in `hy` alone.
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases v
                case ref r =>
                    dsimp only at hy ⊢
                    cases hg : h₁.get r with
                    | none => rw [hg] at hy; exact hy
                    | some o =>
                        rw [hg] at hy
                        dsimp only at hy ⊢
                        cases hgap : ctx.classLookupGap o.cls f with
                        | some reason => rw [hgap] at hy; exact hy
                        | none =>
                          rw [hgap] at hy
                          dsimp only at hy ⊢
                          cases hs : ctx.readSlot o f with
                          | some result => rw [hs] at hy; exact hy
                          | none =>
                            rw [hs] at hy
                            dsimp only at hy ⊢
                            by_cases hp : (ctx.dialect == .python &&
                                ctx.isProperty o.cls f) = true
                            · rw [if_pos hp] at hy ⊢
                              cases hm : ctx.resolveMethod o.cls f with
                              | none => rw [hm] at hy; exact hy
                              | some fn =>
                                  rw [hm] at hy
                                  dsimp only at hy ⊢
                                  by_cases hc : o.captured.isEmpty = true
                                  · rw [if_pos hc] at hy ⊢
                                    exact ihF _ hctx _ _ (hctx.2 _ _ _ hm) _ _ _ _ _ hy hne
                                  · rw [if_neg hc] at hy ⊢
                                    exact ihC _ hctx _ _ (hctx.2 _ _ _ hm) _ _ _ _ _ hy hne
                            · rw [if_neg hp] at hy ⊢; exact hy
                all_goals exact hy
        | listE es =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalList ctx k h ρ es with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inr vs => rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | tupleE es =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalList ctx k h ρ es with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inr vs => rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | dictE kvs =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalPairs ctx k h ρ kvs with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inr ps => rw [ihP _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihP _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | call f args =>
            simp only [evalExpr] at hy ⊢
            rcases hA : evalList ctx k h ρ args with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
            | inr vs =>
                rw [ihL _ hctx _ _ _ _ _ hA (by simp)]
                obtain ⟨vs, kws⟩ := vs
                dsimp only at hy ⊢
                cases hres : Ctx.resolveCall ctx f with
                | some fn =>
                    -- A `@classmethod` reached by name prepends its class; either branch
                    -- is one `applyFunc`, so the same IH closes both.
                    rw [hres] at hy
                    dsimp only at hy ⊢
                    by_cases hcm : fn.isClassMethod = true
                    · rw [if_pos hcm] at hy ⊢
                      exact ihF _ hctx _ _ (hctx.1 _ _ (Ctx.resolveCall_resolve hres)) _ _ _ _ _ hy hne
                    · rw [if_neg hcm] at hy ⊢
                      exact ihF _ hctx _ _ (hctx.1 _ _ (Ctx.resolveCall_resolve hres)) _ _ _ _ _ hy hne
                | none =>
                    rw [hres] at hy
                    dsimp only at hy ⊢
                    cases hg : Env.get ρ f
                    case fn g =>
                        rw [hg] at hy
                        dsimp only at hy ⊢
                        cases hres2 : Ctx.resolve ctx g with
                        | some fn2 =>
                            -- Two `applyFunc` calls now, not one: the unbound-method rule
                            -- splits the receiver off the positionals. Fuel monotonicity is
                            -- indifferent to WHICH arguments are passed, so `ihF` discharges
                            -- both branches -- but the branch has to be taken, or the goal
                            -- and the hypothesis are shaped differently.
                            rw [hres2] at hy
                            dsimp only at hy ⊢
                            -- A `@classmethod` value prepends its class instead of
                            -- splitting a receiver off; a third `applyFunc`, same IH.
                            by_cases hcm : fn2.isClassMethod = true
                            · rw [if_pos hcm] at hy ⊢
                              exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                            · rw [if_neg hcm] at hy ⊢
                              split at hy
                              · next hc =>
                                  simp only [hc, if_true]
                                  exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                              · next hc =>
                                  simp only [hc, if_false, Bool.false_eq_true]
                                  exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                        | none => rw [hres2] at hy; exact hy
                    case clos g cap =>
                        rw [hg] at hy
                        dsimp only at hy ⊢
                        cases hres2 : Ctx.resolve ctx g with
                        | some fn2 => rw [hres2] at hy; exact ihC _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                        | none => rw [hres2] at hy; exact hy
                    case ref addr =>
                        -- A boxed function object (section 47) dispatches to what it
                        -- carries, so this case now recurses where it used to be inert.
                        rw [hg] at hy
                        dsimp only at hy ⊢
                        cases hub : unboxFn h₁ addr with
                        | none => rw [hub] at hy; exact hy
                        | some fv =>
                            rw [hub] at hy
                            cases fv
                            case fn g2 =>
                                dsimp only at hy ⊢
                                cases hr3 : Ctx.resolve ctx g2 with
                                | some fn3 =>
                                    rw [hr3] at hy
                                    exact ihF _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                | none => rw [hr3] at hy; exact hy
                            case clos g2 cap2 =>
                                dsimp only at hy ⊢
                                cases hr3 : Ctx.resolve ctx g2 with
                                | some fn3 =>
                                    rw [hr3] at hy
                                    exact ihC _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                | none => rw [hr3] at hy; exact hy
                            all_goals (dsimp only at hy ⊢; exact hy)
                    -- Every other value in `f`'s slot reaches the builtin path, which may
                    -- now RUN a dunder (`builtinDunderTarget`): one `applyFunc`, not in
                    -- tail position, so the IH rewrites it in place.
                    all_goals
                      (rw [hg] at hy
                       dsimp only at hy ⊢
                       -- `next(it, default)` first: one `applyFunc` whose outcome is
                       -- inspected (a `StopIteration` becomes the default), so the IH
                       -- rewrites it in place and the two sides coincide.
                       cases hnd : nextDefaultTarget ctx h₁ f vs with
                       | some t =>
                           rw [hnd] at hy
                           obtain ⟨r, fn, d⟩ := t
                           dsimp only at hy ⊢
                           obtain ⟨cls, hrm⟩ := nextDefaultTarget_resolves hnd
                           by_cases hk : kws.isEmpty = true
                           · rw [if_pos hk] at hy ⊢
                             rcases hF : applyFunc ctx k h₁ fn (some (.ref r)) [] []
                               with ⟨h₂, r₂⟩
                             rw [hF] at hy
                             cases r₂ <;> first
                               | (cases hy; exact absurd rfl hne)
                               | (rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]
                                  exact hy)
                           · rw [if_neg hk] at hy ⊢; exact hy
                       | none =>
                       rw [hnd] at hy
                       dsimp only at hy ⊢
                       cases hbt : builtinDunderTarget ctx h₁ f vs with
                       | none => rw [hbt] at hy; exact hy
                       | some t =>
                           rw [hbt] at hy
                           obtain ⟨r, cls, m⟩ := t
                           dsimp only at hy ⊢
                           by_cases hk : kws.isEmpty = true
                           · rw [if_pos hk] at hy ⊢
                             cases hrm : Ctx.resolveMethod ctx cls m with
                             | none => rw [hrm] at hy; exact hy
                             | some fn =>
                                 rw [hrm] at hy
                                 dsimp only at hy ⊢
                                 rcases hF : applyFunc ctx k h₁ fn (some r) [] []
                                   with ⟨h₂, r₂⟩
                                 rw [hF] at hy
                                 cases r₂ <;> first
                                   | (cases hy; exact absurd rfl hne)
                                   | (rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]
                                      exact hy)
                           · rw [if_neg hk] at hy ⊢; exact hy)
        | callValue fe args =>
            -- `f(x)(y)`: the callee is evaluated (one `evalExpr`), then the arguments (one
            -- `evalList`), then the value dispatches exactly as a `call` on a name bound
            -- to a function value does -- the same three `applyFunc` shapes for a `.fn`,
            -- `applyClosure` for a `.clos`, and the boxed-function-object unwrapping.
            simp only [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ fe with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val fv =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalList ctx k h₁ ρ args with ⟨h₂, s⟩
                rw [hB] at hy
                cases s with
                | inl r₂ =>
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                | inr vs =>
                    rw [ihL _ hctx _ _ _ _ _ hB (by simp)]
                    dsimp only at hy ⊢
                    -- A class value re-dispatches to the `alloc` rule: one `evalExpr`.
                    cases hcv : classValueOwner fv with
                    | some owner =>
                        rw [hcv] at hy
                        exact ihE _ hctx _ _ _ _ _ hy hne
                    | none =>
                    rw [hcv] at hy
                    dsimp only at hy ⊢
                    cases fv
                    case fn g =>
                        dsimp only at hy ⊢
                        cases hres2 : Ctx.resolve ctx g with
                        | some fn2 =>
                            rw [hres2] at hy
                            dsimp only at hy ⊢
                            by_cases hcm : fn2.isClassMethod = true
                            · rw [if_pos hcm] at hy ⊢
                              exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                            · rw [if_neg hcm] at hy ⊢
                              split at hy
                              · next hc =>
                                  simp only [hc, if_true]
                                  exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                              · next hc =>
                                  simp only [hc, if_false, Bool.false_eq_true]
                                  exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                        | none => rw [hres2] at hy; exact hy
                    case clos g cap =>
                        dsimp only at hy ⊢
                        cases hres2 : Ctx.resolve ctx g with
                        | some fn2 => rw [hres2] at hy; exact ihC _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                        | none => rw [hres2] at hy; exact hy
                    case ref addr =>
                        dsimp only at hy ⊢
                        cases hub : unboxFn h₂ addr with
                        | none => rw [hub] at hy; exact hy
                        | some fv2 =>
                            rw [hub] at hy
                            cases fv2
                            case fn g2 =>
                                dsimp only at hy ⊢
                                cases hr3 : Ctx.resolve ctx g2 with
                                | some fn3 =>
                                    rw [hr3] at hy
                                    exact ihF _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                | none => rw [hr3] at hy; exact hy
                            case clos g2 cap2 =>
                                dsimp only at hy ⊢
                                cases hr3 : Ctx.resolve ctx g2 with
                                | some fn3 =>
                                    rw [hr3] at hy
                                    exact ihC _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                | none => rw [hr3] at hy; exact hy
                            all_goals (dsimp only at hy ⊢; exact hy)
                    all_goals (dsimp only at hy ⊢; exact hy)
        | mcall recv m args =>
            rw [evalExpr] at hy ⊢
            rcases hA : evalExpr ctx k h ρ recv with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases v
                case fn g =>
                    -- A CLASS value receiver (`Cache.__init__(self, ...)`) now dispatches
                    -- to the class's method with the first positional split off as the
                    -- receiver, so this case recurses where it used to be inert.
                    dsimp only at hy ⊢
                    rcases hB : evalList ctx k h₁ ρ args with ⟨h₂, s⟩
                    rw [hB] at hy
                    cases s with
                    | inl e' =>
                        cases e' <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                    | inr vs =>
                        rw [ihL _ hctx _ _ _ _ _ hB (by simp)]
                        dsimp only at hy ⊢
                        -- three nested branches now: the `classDefines` guard, the
                        -- method lookup, and splitting the receiver off the positionals.
                        cases hcd : Ctx.classDefines ctx (ctx.classKeyOfValue g) m with
                        | false => simp only [hcd, Bool.false_eq_true, if_false] at hy ⊢; exact hy
                        | true =>
                            simp only [hcd, if_true] at hy ⊢
                            cases hrm : Ctx.resolveMethod ctx (ctx.classKeyOfValue g) m with
                            | none => simp only [hrm] at hy ⊢; exact hy
                            | some fn2 =>
                                simp only [hrm] at hy ⊢
                                -- `@classmethod`: the class value goes in as the first
                                -- positional; otherwise the receiver is split off.
                                by_cases hcm : fn2.isClassMethod = true
                                · rw [if_pos hcm] at hy ⊢
                                  exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                                · rw [if_neg hcm] at hy ⊢
                                  cases hvs : vs.1 with
                                  | nil => simp only [hvs] at hy ⊢; exact hy
                                  | cons recv rest =>
                                      simp only [hvs] at hy ⊢
                                      exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                case ref rr =>
                    dsimp only at hy ⊢
                    by_cases ha : ctx.usesAttributeCall h₁ rr m = true
                    · rw [if_pos ha] at hy ⊢
                      rcases hc : evalExpr ctx k h₁ (("<mcall:receiver>", .ref rr) :: ρ)
                          (.field (.name "<mcall:receiver>") m) with ⟨hc', result⟩
                      rw [hc] at hy
                      cases result with
                      | val callee =>
                          rw [ihE _ hctx _ _ _ _ _ hc (by simp)]
                          dsimp only at hy ⊢
                          rcases hB : evalList ctx k hc' ρ args with ⟨h₂, s⟩
                          rw [hB] at hy
                          cases s with
                          | inl r₂ =>
                              cases r₂ <;> first
                                | (cases hy; exact absurd rfl hne)
                                | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                          | inr vs =>
                              rw [ihL _ hctx _ _ _ _ _ hB (by simp)]
                              dsimp only at hy ⊢
                              cases callee with
                              | fn g =>
                                  dsimp only at hy ⊢
                                  cases hres2 : Ctx.resolve ctx g with
                                  | some fn2 =>
                                      rw [hres2] at hy
                                      dsimp only at hy ⊢
                                      by_cases hcm : fn2.isClassMethod = true
                                      · rw [if_pos hcm] at hy ⊢
                                        exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                      · rw [if_neg hcm] at hy ⊢
                                        split at hy
                                        · next hc =>
                                            simp only [hc, if_true]
                                            exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                        · next hc =>
                                            simp only [hc, if_false, Bool.false_eq_true]
                                            exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                  | none => rw [hres2] at hy; exact hy
                              | clos g cap =>
                                  dsimp only at hy ⊢
                                  cases hres2 : Ctx.resolve ctx g with
                                  | some fn2 => rw [hres2] at hy; exact ihC _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                  | none => rw [hres2] at hy; exact hy
                              | ref addr =>
                                  dsimp only at hy ⊢
                                  cases hub : unboxFn h₂ addr with
                                  | none => rw [hub] at hy; exact hy
                                  | some fv2 =>
                                      rw [hub] at hy
                                      cases fv2 with
                                      | fn g2 =>
                                          dsimp only at hy ⊢
                                          cases hr3 : Ctx.resolve ctx g2 with
                                          | some fn3 =>
                                              rw [hr3] at hy
                                              exact ihF _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                          | none => rw [hr3] at hy; exact hy
                                      | clos g2 cap2 =>
                                          dsimp only at hy ⊢
                                          cases hr3 : Ctx.resolve ctx g2 with
                                          | some fn3 =>
                                              rw [hr3] at hy
                                              exact ihC _ hctx _ _ (hctx.1 _ _ hr3) _ _ _ _ _ hy hne
                                          | none => rw [hr3] at hy; exact hy
                                      | _ => dsimp only at hy ⊢; exact hy
                              | _ => dsimp only at hy ⊢; exact hy
                      | exn ex => rw [ihE _ hctx _ _ _ _ _ hc (by simp)]; exact hy
                      | hole label => rw [ihE _ hctx _ _ _ _ _ hc (by simp)]; exact hy
                      | outOfFuel => cases hy; exact absurd rfl hne
                    · rw [if_neg ha] at hy ⊢
                      rcases hB : evalList ctx k h₁ ρ args with ⟨h₂, s⟩
                      rw [hB] at hy
                      cases s with
                      | inl e' =>
                          cases e' <;> first
                            | (cases hy; exact absurd rfl hne)
                            | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                      | inr vs =>
                          rw [ihL _ hctx _ _ _ _ _ hB (by simp)]
                          dsimp only at hy ⊢
                          cases him : Iteration.containerMethod ctx.dialect h₂ (.ref rr) m vs.1 vs.2 with
                          | some result => rw [him] at hy; exact hy
                          | none =>
                          rw [him] at hy
                          dsimp only at hy ⊢
                          cases hget : Heap.get h₂ rr with
                          | none => rw [hget] at hy; exact hy
                          | some o =>
                              rw [hget] at hy
                              dsimp only at hy ⊢
                              cases hrm : Ctx.resolveMethod ctx o.cls m with
                              -- No method of that name. For a **module object** this is not
                              -- the end: the name may be a *field* holding a function value,
                              -- which is then applied with no receiver (`Semantics`, `.mcall`).
                              -- That is a recursive call, so this branch — which used to be a
                              -- bare hole — now needs the same induction hypotheses the
                              -- resolved case does. Softening the statement instead was the
                              -- alternative and is not one.
                              | none =>
                                  rw [hrm] at hy
                                  dsimp only at hy ⊢
                                  -- Boxed containers, step 3: a container payload takes
                                  -- the builtin path, which calls `Stdlib.method` -- no
                                  -- recursion and no fuel, so both sides are the same term.
                                  cases hpay : o.payload.toVal with
                                  | some pay => simp only [hpay] at hy ⊢; exact hy
                                  | none =>
                                    simp only [hpay] at hy ⊢
                                    -- The field lookup runs for every object now (the
                                    -- callable-attribute rule, docs/languages.md §10.9); the
                                    -- module/instance distinction is only in the hole
                                    -- labels, so the non-callable arms are `exact hy`.
                                    cases hf : List.find? (fun x => x.1 == m) o.fields with
                                      | none => rw [hf] at hy; exact hy
                                      | some p =>
                                        obtain ⟨_, mv⟩ := p
                                        rw [hf] at hy
                                        cases mv with
                                        | fn g =>
                                            dsimp only at hy ⊢
                                            cases hres2 : Ctx.resolve ctx g with
                                            | some fn2 =>
                                                rw [hres2] at hy
                                                exact ihF _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                            | none => rw [hres2] at hy; exact hy
                                        | clos g cap =>
                                            dsimp only at hy ⊢
                                            cases hres2 : Ctx.resolve ctx g with
                                            | some fn2 =>
                                                rw [hres2] at hy
                                                exact ihC _ hctx _ _ (hctx.1 _ _ hres2) _ _ _ _ _ hy hne
                                            | none => rw [hres2] at hy; exact hy
                                        | int _ => exact hy
                                        | str _ => exact hy
                                        | bool _ => exact hy
                                        | float _ => exact hy
                                        | unit => exact hy
                                        | list _ => exact hy
                                        | tuple _ => exact hy
                                        | dict _ => exact hy
                                        | ref _ => exact hy
                                        | clsClos _ _ => exact hy
                                        | bobj _ _ => exact hy
                                          | iref _ _ => exact hy
                              | some fn =>
                                  rw [hrm] at hy
                                  dsimp only at hy ⊢
                                  -- `@classmethod` passes the class with no receiver; the
                                  -- instance/closure split below is the ordinary case.
                                  by_cases hcm : fn.isClassMethod = true
                                  · rw [if_pos hcm] at hy ⊢
                                    exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                                  · rw [if_neg hcm] at hy ⊢
                                    by_cases hcap : o.captured.isEmpty = true
                                    · rw [if_pos hcap] at hy ⊢
                                      exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                                    · rw [if_neg hcap] at hy ⊢
                                      exact ihC _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                -- An instance of a class with a builtin base (`Val.bobj`) dispatches to
                -- the class's own method when it has one, and otherwise to `Stdlib`.
                -- Only the first branch is a recursive call, so only it needs an IH.
                case bobj bcls pay =>
                    dsimp only at hy ⊢
                    rcases hB : evalList ctx k h₁ ρ args with ⟨h₂, s⟩
                    rw [hB] at hy
                    cases s with
                    | inl e' =>
                        cases e' <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                    | inr vs =>
                        rw [ihL _ hctx _ _ _ _ _ hB (by simp)]
                        dsimp only at hy ⊢
                        by_cases hcd : Ctx.classDefines ctx bcls m = true
                        · rw [if_pos hcd] at hy ⊢
                          cases hrm : Ctx.resolveMethod ctx bcls m with
                          | none => rw [hrm] at hy; exact hy
                          | some fn =>
                              rw [hrm] at hy
                              dsimp only at hy ⊢
                              exact ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hy hne
                        · rw [if_neg hcd] at hy ⊢
                          exact hy
                all_goals
                  (dsimp only at hy ⊢
                   rcases hB : evalList ctx k h₁ ρ args with ⟨h₂, s⟩
                   rw [hB] at hy
                   cases s with
                   | inl e' =>
                       cases e' <;> first
                         | (cases hy; exact absurd rfl hne)
                         | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                   | inr vs =>
                       rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
        | alloc cls args =>
            simp only [evalExpr, Heap.alloc] at hy ⊢
            rcases hA : evalList ctx k h ρ args with ⟨h₁, s⟩
            rw [hA] at hy
            cases s with
            | inl r₁ =>
                cases r₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihL _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
            | inr vs =>
                rw [ihL _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                -- Legacy builtin-base allocation is a fuel-free computation.
                cases hbb : Ctx.builtinBase ctx cls with
                | some bb => rw [hbb] at hy; exact hy
                | none =>
                rw [hbb] at hy
                dsimp only at hy ⊢
                cases hgap : ctx.constructionGap cls with
                | some reason => rw [hgap] at hy; exact hy
                | none =>
                rw [hgap] at hy
                dsimp only at hy ⊢
                cases hcap : ctx.allocationCaptures ρ cls with
                | none => rw [hcap] at hy; exact hy
                | some cap =>
                rw [hcap] at hy
                dsimp only at hy ⊢
                cases hrm : Ctx.resolveCtor ctx cls with
                | none => rw [hrm] at hy; exact hy
                | some fn =>
                  rw [hrm] at hy
                  dsimp only at hy ⊢
                  by_cases hcm : (ctx.dialect == .python && fn.isClassMethod) = true
                  · rw [if_pos hcm] at hy ⊢
                    by_cases hc : cap.isEmpty = true
                    · rw [if_pos hc] at hy ⊢
                      rcases hC : applyFunc ctx k (h₁ ++ [{ cls := cls, fields := [], captured := cap }]) fn none ((ctx.instanceClassValue { cls := cls, fields := [], captured := cap }) :: vs.1) vs.2 with ⟨h₃, r₃⟩
                      rw [hC] at hy
                      cases r₃ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihF _ hctx _ _ (resolveCtor_covered hctx hrm) _ _ _ _ _ hC (by simp)]; exact hy)
                    · rw [if_neg hc] at hy ⊢
                      rcases hC : applyClosure ctx k (h₁ ++ [{ cls := cls, fields := [], captured := cap }]) fn cap ((ctx.instanceClassValue { cls := cls, fields := [], captured := cap }) :: vs.1) vs.2 with ⟨h₃, r₃⟩
                      rw [hC] at hy
                      cases r₃ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihC _ hctx _ _ (resolveCtor_covered hctx hrm) _ _ _ _ _ hC (by simp)]; exact hy)
                  · rw [if_neg hcm] at hy ⊢
                    by_cases hc : cap.isEmpty = true
                    · rw [if_pos hc] at hy ⊢
                      rcases hC : applyFunc ctx k (h₁ ++ [{ cls := cls, fields := [], captured := cap }]) fn (some (.ref h₁.length)) vs.1 vs.2 with ⟨h₃, r₃⟩
                      rw [hC] at hy
                      cases r₃ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihF _ hctx _ _ (resolveCtor_covered hctx hrm) _ _ _ _ _ hC (by simp)]; exact hy)
                    · rw [if_neg hc] at hy ⊢
                      rcases hC : applyClosure ctx k (h₁ ++ [{ cls := cls, fields := [], captured := cap }]) fn (if fn.isMethod then ("self", .ref h₁.length) :: cap else cap) vs.1 vs.2 with ⟨h₃, r₃⟩
                      rw [hC] at hy
                      cases r₃ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihC _ hctx _ _ (resolveCtor_covered hctx hrm) _ _ _ _ _ hC (by simp)]; exact hy)
      · intro ctx hctx h fn hfree self? vs kws h' r hy hne
        simp only [applyFunc] at hy ⊢
        by_cases hk : (kwargsRejected fn kws || posRejected fn vs || signatureRejected fn vs kws) = true
        · rw [if_pos hk] at hy ⊢; exact hy
        rw [if_neg hk] at hy ⊢
        -- Class-attribute defaults are seeded from the heap before `bindParams`. The seed
        -- is fuel-free, so both sides scrutinise the same term: a hole closes by `exact hy`,
        -- and the success branch is the pre-existing proof with `base'` for the base.
        rcases hseed : seedClassAttrDefaults ctx h fn (selfEnv self?) vs kws with l | base'
        · rw [hseed] at hy; exact hy
        rw [hseed] at hy
        -- the goal still holds `match Sum.inr base' with …`; reduce it to the arm before splitting
        dsimp only at hy ⊢
        split at hy <;> first
          | (cases hy; exact absurd rfl hne)
          | (rw [ihS _ hctx _ _ _ hfree _ _ (by assumption)
                (by first | assumption | simp | (cases hy; exact hne))]
             first | exact hy | (split <;> first | exact hy | simp_all))
      · intro ctx hctx h fn hfree cap vs kws h' r hy hne
        simp only [applyClosure] at hy ⊢
        by_cases hk : (kwargsRejected fn kws || posRejected fn vs || signatureRejected fn vs kws) = true
        · rw [if_pos hk] at hy ⊢; exact hy
        rw [if_neg hk] at hy ⊢
        rcases hseed : seedClassAttrDefaults ctx h fn cap vs kws with l | base'
        · rw [hseed] at hy; exact hy
        rw [hseed] at hy
        -- the goal still holds `match Sum.inr base' with …`; reduce it to the arm before splitting
        dsimp only at hy ⊢
        split at hy <;> first
          | (cases hy; exact absurd rfl hne)
          | (rw [ihS _ hctx _ _ _ hfree _ _ (by assumption)
                (by first | assumption | simp | (cases hy; exact hne))]
             first | exact hy | (split <;> first | exact hy | simp_all))
      · intro ctx hctx h ρ es h' r hy hne
        cases es with
        | nil => exact hy
        | cons a as =>
            -- The three starred argument forms are dispatched on syntactically, before
            -- `evalExpr` runs, so each needs its own step; the operand is still evaluated
            -- by `evalExpr` and the tail by `evalList`, so the induction hypotheses are
            -- the same two.
            cases a
            case starred e =>
                simp only [evalList] at hy ⊢
                rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
                rw [hA] at hy
                cases r₁ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val v =>
                    rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                    dsimp only at hy ⊢
                    cases hit : Val.iterable (v.unbox h₁) with
                    | none => rw [hit] at hy; exact hy
                    | some xs =>
                        rw [hit] at hy
                        dsimp only at hy ⊢
                        rcases hB : evalList ctx k h₁ ρ as with ⟨h₂, s⟩
                        rw [hB] at hy
                        cases s with
                        | inr vs => rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                        | inl r₂ =>
                            cases r₂ <;> first
                              | (cases hy; exact absurd rfl hne)
                              | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
            case dstarred e =>
                simp only [evalList] at hy ⊢
                rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
                rw [hA] at hy
                cases r₁ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val v =>
                    rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                    dsimp only at hy ⊢
                    cases hit : strKeyed (v.unbox h₁) with
                    | none => rw [hit] at hy; exact hy
                    | some ks =>
                        rw [hit] at hy
                        dsimp only at hy ⊢
                        rcases hB : evalList ctx k h₁ ρ as with ⟨h₂, s⟩
                        rw [hB] at hy
                        cases s with
                        | inr vs => rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                        | inl r₂ =>
                            cases r₂ <;> first
                              | (cases hy; exact absurd rfl hne)
                              | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
            case kwargE kk e =>
                simp only [evalList] at hy ⊢
                rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
                rw [hA] at hy
                cases r₁ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val v =>
                    rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                    dsimp only at hy ⊢
                    rcases hB : evalList ctx k h₁ ρ as with ⟨h₂, s⟩
                    rw [hB] at hy
                    cases s with
                    | inr vs => rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                    | inl r₂ =>
                        cases r₂ <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
            all_goals
              (simp only [evalList] at hy ⊢
               rcases hA : evalExpr ctx k h ρ _ with ⟨h₁, r₁⟩
               rw [hA] at hy
               cases r₁ with
               | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
               | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
               | outOfFuel => cases hy; exact absurd rfl hne
               | val v =>
                   rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                   dsimp only at hy ⊢
                   rcases hB : evalList ctx k h₁ ρ as with ⟨h₂, s⟩
                   rw [hB] at hy
                   cases s with
                   | inr vs => rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                   | inl r₂ =>
                       cases r₂ <;> first
                         | (cases hy; exact absurd rfl hne)
                         | (rw [ihL _ hctx _ _ _ _ _ hB (by simp)]; exact hy))
      · intro ctx hctx h ρ ps h' r hy hne
        cases ps with
        | nil => exact hy
        | cons kv ps =>
            obtain ⟨ke, ve⟩ := kv
            simp only [evalPairs] at hy ⊢
            rcases hA : evalExpr ctx k h ρ ke with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val kvv =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ ve with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn v => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val vvv =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    dsimp only at hy ⊢
                    rcases hC : evalPairs ctx k h₂ ρ ps with ⟨h₃, s⟩
                    rw [hC] at hy
                    cases s with
                    | inr rest => rw [ihP _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                    | inl r₃ =>
                        cases r₃ <;> first
                          | (cases hy; exact absurd rfl hne)
                          | (rw [ihP _ hctx _ _ _ _ _ hC (by simp)]; exact hy)
      · intro ctx hctx h ρ st hfree h' c hy hne
        cases st with
        | skip => exact hy
        | brk => exact hy
        | cont => exact hy
        | hole l => exact hy
        | del x => exact hy
        | declGlobal x => exact hy
        -- `del e[i]`: same shape as `setIndex` with one level fewer.
        | delIndex a b =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn e => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val ev =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases ev
                case ref r =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ b with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ with
                    | exn e => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                    | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                    | outOfFuel => cases hy; exact absurd rfl hne
                    | val iv =>
                        rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                        dsimp only at hy ⊢
                        -- Only the ordinary-instance arm recurses (`__delitem__`); the
                        -- payload arms are fuel-free.
                        cases hp : h₂.payload r with
                        | list vs => rw [hp] at hy; exact hy
                        | dict kvs => rw [hp] at hy; exact hy
                        | tuple vs => rw [hp] at hy; exact hy
                        | none =>
                            rw [hp] at hy
                            dsimp only at hy ⊢
                            cases hd : ctx.dunderOn h₂ (.ref r) "__delitem__" with
                            | none => rw [hd] at hy; exact hy
                            | some rf =>
                                obtain ⟨r', fn⟩ := rf
                                rw [hd] at hy
                                dsimp only at hy ⊢
                                obtain ⟨cls, hrm⟩ := Ctx.dunderOn_resolves hd
                                rcases hF : applyFunc ctx k h₂ fn (some (.ref r)) [iv] [] with ⟨h₃, r₃⟩
                                rw [hF] at hy
                                cases r₃ <;> first
                                  | (cases hy; exact absurd rfl hne)
                                  | (rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy)
                all_goals (dsimp only at hy ⊢; exact hy)
        -- Boxed containers, step 3: `setIndex` recurses now, so it needs the same
        -- three-level unfolding `setDerefIref` uses -- one level per sub-expression, in
        -- the evaluation order the semantics actually uses (value, target, index).
        | setIndex a b c =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ c with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn e => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val vv =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ a with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn e => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val ev =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    cases ev
                    case ref r =>
                        dsimp only at hy ⊢
                        rcases hC : evalExpr ctx k h₂ ρ b with ⟨h₃, r₃⟩
                        rw [hC] at hy
                        cases r₃ with
                        | exn e => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | hole l => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | outOfFuel => cases hy; exact absurd rfl hne
                        | val iv =>
                            rw [ihE _ hctx _ _ _ _ _ hC (by simp)]
                            dsimp only at hy ⊢
                            -- Only the ordinary-instance arm recurses (`__setitem__`);
                            -- the payload arms are fuel-free.
                            cases hp : h₃.payload r with
                            | list vs => rw [hp] at hy; exact hy
                            | dict kvs => rw [hp] at hy; exact hy
                            | tuple vs => rw [hp] at hy; exact hy
                            | none =>
                                rw [hp] at hy
                                dsimp only at hy ⊢
                                cases hd : ctx.dunderOn h₃ (.ref r) "__setitem__" with
                                | none => rw [hd] at hy; exact hy
                                | some rf =>
                                    obtain ⟨r', fn⟩ := rf
                                    rw [hd] at hy
                                    dsimp only at hy ⊢
                                    obtain ⟨cls, hrm⟩ := Ctx.dunderOn_resolves hd
                                    rcases hF : applyFunc ctx k h₃ fn (some (.ref r)) [iv, vv] [] with ⟨h₄, r₄⟩
                                    rw [hF] at hy
                                    cases r₄ <;> first
                                      | (cases hy; exact absurd rfl hne)
                                      | (rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy)
                    all_goals (dsimp only at hy ⊢; exact hy)
        -- `xs[lo:hi:st] = v`: `setIndex`'s shape with two more bound levels. Order is
        -- the semantics' -- value, target (must be a ref), lower, upper, step.
        | setSlice a lo hi st c =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ c with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn e => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val vv =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hB : evalExpr ctx k h₁ ρ a with ⟨h₂, r₂⟩
                rw [hB] at hy
                cases r₂ with
                | exn e => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                | outOfFuel => cases hy; exact absurd rfl hne
                | val ev =>
                    rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                    cases ev
                    case ref r =>
                        dsimp only at hy ⊢
                        rcases hC : evalExpr ctx k h₂ ρ lo with ⟨h₃, r₃⟩
                        rw [hC] at hy
                        cases r₃ with
                        | exn e => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | hole l => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | outOfFuel => cases hy; exact absurd rfl hne
                        | val lv =>
                            rw [ihE _ hctx _ _ _ _ _ hC (by simp)]
                            dsimp only at hy ⊢
                            rcases hD : evalExpr ctx k h₃ ρ hi with ⟨h₄, r₄⟩
                            rw [hD] at hy
                            cases r₄ with
                            | exn e => rw [ihE _ hctx _ _ _ _ _ hD (by simp)]; exact hy
                            | hole l => rw [ihE _ hctx _ _ _ _ _ hD (by simp)]; exact hy
                            | outOfFuel => cases hy; exact absurd rfl hne
                            | val hv =>
                                rw [ihE _ hctx _ _ _ _ _ hD (by simp)]
                                dsimp only at hy ⊢
                                rcases hF : evalExpr ctx k h₄ ρ st with ⟨h₅, r₅⟩
                                rw [hF] at hy
                                cases r₅ <;> first
                                  | (cases hy; exact absurd rfl hne)
                                  | (rw [ihE _ hctx _ _ _ _ _ hF (by simp)]; exact hy)
                    all_goals (dsimp only at hy ⊢; exact hy)
        -- `del xs[lo:hi:st]`: `delIndex`'s shape with two more bound levels.
        | delSlice a lo hi st =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ a with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn e => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val ev =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases ev
                case ref r =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ lo with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ with
                    | exn e => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                    | hole l => rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy
                    | outOfFuel => cases hy; exact absurd rfl hne
                    | val lv =>
                        rw [ihE _ hctx _ _ _ _ _ hB (by simp)]
                        dsimp only at hy ⊢
                        rcases hC : evalExpr ctx k h₂ ρ hi with ⟨h₃, r₃⟩
                        rw [hC] at hy
                        cases r₃ with
                        | exn e => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | hole l => rw [ihE _ hctx _ _ _ _ _ hC (by simp)]; exact hy
                        | outOfFuel => cases hy; exact absurd rfl hne
                        | val hv =>
                            rw [ihE _ hctx _ _ _ _ _ hC (by simp)]
                            dsimp only at hy ⊢
                            rcases hD : evalExpr ctx k h₃ ρ st with ⟨h₄, r₄⟩
                            rw [hD] at hy
                            cases r₄ <;> first
                              | (cases hy; exact absurd rfl hne)
                              | (rw [ihE _ hctx _ _ _ _ _ hD (by simp)]; exact hy)
                all_goals (dsimp only at hy ⊢; exact hy)
        -- `006-reduce-remaining-holes`, Story 5: `*p = v` -- same shape as
        -- `setField`'s `ref`/non-object split, one constructor case instead of three.
        | setDerefIref p v =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ p with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn e => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val pv =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases pv
                case iref r sel =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ v with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                -- `011-reach-80pct-structural-rework` US1: the new scalar-box `ref` arm.
                case ref r =>
                    dsimp only at hy ⊢
                    cases hbc : h₁.boxCell r <;> (try rw [hbc] at hy) <;> dsimp only at hy ⊢
                    · exact hy
                    · rcases hB : evalExpr ctx k h₁ ρ v with ⟨h₂, r₂⟩
                      rw [hB] at hy
                      cases r₂ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                all_goals (dsimp only at hy ⊢; exact hy)
        | tryFinally a b =>
            simp only [controlCovered, Bool.and_eq_true] at hfree
            simp only [execStmt] at hy ⊢
            rcases hA : execStmt ctx k h ρ a with ⟨h₁, c₁⟩
            rw [hA] at hy
            cases c₁ with
            | outOfFuel => cases hy; exact absurd rfl hne
            | hole l =>
                rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                exact hy
            | normal ρ' =>
                rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                exact ihS _ hctx _ _ _ hfree.2 _ _ hy hne
            | ret v ρ' | exn v ρ' =>
                rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                dsimp only [Ctl.env] at hy ⊢
                rcases hB : execStmt ctx k h₁ ρ' b with ⟨h₂, c₂⟩
                rw [hB] at hy
                cases c₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihS _ hctx _ _ _ hfree.2 _ _ hB (by simp)]; exact hy)
            | brk ρ' | cont ρ' =>
                rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                dsimp only [Ctl.env] at hy ⊢
                rcases hB : execStmt ctx k h₁ ρ' b with ⟨h₂, c₂⟩
                rw [hB] at hy
                cases c₂ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihS _ hctx _ _ _ hfree.2 _ _ hB (by simp)]; exact hy)
        | expr e =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | assign x e =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | setGlobal x e =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | ret e =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | raise e =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy)
        | setField re f ve =>
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ re with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                cases v
                case ref addr =>
                    dsimp only at hy ⊢
                    rcases hB : evalExpr ctx k h₁ ρ ve with ⟨h₂, r₂⟩
                    rw [hB] at hy
                    cases r₂ <;> first
                      | (cases hy; exact absurd rfl hne)
                      | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy)
                case fn g =>
                    -- Boxing evaluates the right-hand side IN THE POST-ALLOCATION HEAP,
                    -- so the recursion is at `(boxFn h₁ _).1`, not at `h₁`.
                    by_cases hshared : ctx.isSharedClassValue (Val.fn g) = true
                    · simp only [hshared, if_true] at hy ⊢; exact hy
                    simp only [hshared, if_false] at hy ⊢
                    cases re <;> dsimp only [isFnVal] at hy ⊢ <;>
                      first
                        | exact hy
                        | (generalize hbx : boxFn h₁ (Val.fn g) = bx at hy ⊢
                           obtain ⟨hb, addr⟩ := bx
                           rcases hB : evalExpr ctx k hb ρ ve with ⟨h₂, r₂⟩
                           rw [hB] at hy
                           cases r₂ <;> first
                             | (cases hy; exact absurd rfl hne)
                             | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy))
                case clos g cap =>
                    -- Boxing evaluates the right-hand side IN THE POST-ALLOCATION HEAP,
                    -- so the recursion is at `(boxFn h₁ _).1`, not at `h₁`.
                    simp only [Ctx.isSharedClassValue, Bool.and_false, if_false] at hy ⊢
                    cases re <;> dsimp only [isFnVal] at hy ⊢ <;>
                      first
                        | exact hy
                        | (generalize hbx : boxFn h₁ (Val.clos g cap) = bx at hy ⊢
                           obtain ⟨hb, addr⟩ := bx
                           rcases hB : evalExpr ctx k hb ρ ve with ⟨h₂, r₂⟩
                           rw [hB] at hy
                           cases r₂ <;> first
                             | (cases hy; exact absurd rfl hne)
                             | (rw [ihE _ hctx _ _ _ _ _ hB (by simp)]; exact hy))
                all_goals (dsimp only at hy ⊢; exact hy)
        | seq a b =>
            simp only [controlCovered, Bool.and_eq_true] at hfree
            simp only [execStmt] at hy ⊢
            rcases hA : execStmt ctx k h ρ a with ⟨h₁, c₁⟩
            rw [hA] at hy
            cases c₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                 first
                   | exact hy
                   | exact ihS _ hctx _ _ _ hfree.2 _ _ hy hne)
        | breakBlock a =>
            have hb : controlCovered a = true := by simpa [controlCovered] using hfree
            simp only [execStmt] at hy ⊢
            rcases hA : execStmt ctx k h ρ a with ⟨h₁, c₁⟩
            rw [hA] at hy
            cases c₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihS _ hctx _ _ _ hb _ _ hA (by simp)]; exact hy)
        | tryCatch a x hd =>
            simp only [controlCovered, Bool.and_eq_true] at hfree
            simp only [execStmt] at hy ⊢
            rcases hA : execStmt ctx k h ρ a with ⟨h₁, c₁⟩
            rw [hA] at hy
            cases c₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihS _ hctx _ _ _ hfree.1 _ _ hA (by simp)]
                 first
                   | exact hy
                   | exact ihS _ hctx _ _ _ hfree.2 _ _ hy hne)
        | ifte cnd t el =>
            simp only [controlCovered, Bool.and_eq_true] at hfree
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ cnd with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hT : evalTruthWith ctx h₁ v (fun fn self => applyFunc ctx k h₁ fn (some self) [] []) with ⟨ht, rt⟩
                rw [hT] at hy
                cases rt with
                | outOfFuel => cases hy; exact absurd rfl hne
                | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | val test =>
                    rw [ihT _ hctx _ _ _ _ hT (by simp)]
                    dsimp only at hy ⊢
                    by_cases hv : test.truthy = true
                    · rw [if_pos hv] at hy ⊢
                      exact ihS _ hctx _ _ _ hfree.1 _ _ hy hne
                    · rw [if_neg hv] at hy ⊢
                      exact ihS _ hctx _ _ _ hfree.2 _ _ hy hne
        | loop cnd bdy =>
            have hb : controlCovered bdy = true := by simpa [controlCovered] using hfree
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ cnd with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                rcases hT : evalTruthWith ctx h₁ v (fun fn self => applyFunc ctx k h₁ fn (some self) [] []) with ⟨ht, rt⟩
                rw [hT] at hy
                cases rt with
                | outOfFuel => cases hy; exact absurd rfl hne
                | exn ex => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | hole l => rw [ihT _ hctx _ _ _ _ hT (by simp)]; exact hy
                | val test =>
                    rw [ihT _ hctx _ _ _ _ hT (by simp)]
                    dsimp only at hy ⊢
                    by_cases hv : test.truthy = true
                    · rw [if_pos hv] at hy ⊢
                      rcases hB : execStmt ctx k ht ρ bdy with ⟨h₂, c₂⟩
                      rw [hB] at hy
                      cases c₂ <;> first
                        | (cases hy; exact absurd rfl hne)
                        | (rw [ihS _ hctx _ _ _ hb _ _ hB (by simp)]
                           first
                             | exact hy
                             | exact ihS _ hctx _ _ _ hfree _ _ hy hne)
                    · rw [if_neg hv] at hy ⊢; exact hy
        | forIn x e bdy =>
            have hb : controlCovered bdy = true := by simpa [controlCovered] using hfree
            simp only [execStmt] at hy ⊢
            rcases hA : evalExpr ctx k h ρ e with ⟨h₁, r₁⟩
            rw [hA] at hy
            cases r₁ with
            | exn v => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | hole l => rw [ihE _ hctx _ _ _ _ _ hA (by simp)]; exact hy
            | outOfFuel => cases hy; exact absurd rfl hne
            | val v =>
                rw [ihE _ hctx _ _ _ _ _ hA (by simp)]
                dsimp only at hy ⊢
                -- Boxed containers §4: a ref with a payload iterates live and is a
                -- different recursive call, so it is dispatched before `iterable`.
                cases v with
                | ref rr =>
                    dsimp only at hy ⊢
                    cases hpay : h₁.payload rr with
                    | none =>
                        rw [hpay] at hy
                        dsimp only at hy ⊢
                        -- The iteration protocol: `__iter__` is one `applyFunc`; what it
                        -- returns is driven by a synthesised statement (`ihS`), a live
                        -- boxed loop (`ihRef`) or a snapshot (`ihR`). The sequence
                        -- protocol is a synthesised statement too.
                        cases hdi : ctx.dunderOn h₁ (Val.ref rr) "__iter__" with
                        | some rf =>
                            obtain ⟨ri, fn⟩ := rf
                            rw [hdi] at hy
                            dsimp only at hy ⊢
                            obtain ⟨cls, hrm⟩ := Ctx.dunderOn_resolves hdi
                            rcases hF : applyFunc ctx k h₁ fn (some (.ref ri)) [] [] with ⟨h₂, r₂⟩
                            rw [hF] at hy
                            cases r₂ with
                            | exn v => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                            | hole l => rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]; exact hy
                            | outOfFuel => cases hy; exact absurd rfl hne
                            | val it =>
                                rw [ihF _ hctx _ _ (hctx.2 _ _ _ hrm) _ _ _ _ _ hF (by simp)]
                                dsimp only at hy ⊢
                                cases hdn : ctx.dunderOn h₂ it "__next__" with
                                | some _ =>
                                    rw [hdn] at hy
                                    exact ihS _ hctx _ _ _ (by simp [nextDriver, controlCovered, hb]) _ _ hy hne
                                | none => rw [hdn] at hy; exact hy
                        | none =>
                            rw [hdi] at hy
                            dsimp only at hy ⊢
                            cases hdg : ctx.dunderOn h₁ (Val.ref rr) "__getitem__" with
                            | some _ =>
                                rw [hdg] at hy
                                exact ihS _ hctx _ _ _ (by simp [nextDriver, controlCovered, hb]) _ _ hy hne
                            | none =>
                                rw [hdg] at hy
                                dsimp only at hy ⊢
                                cases hit : Val.iterable (Val.ref rr) with
                                | none => rw [hit] at hy; exact hy
                                | some vs =>
                                    rw [hit] at hy
                                    exact ihR _ hctx _ _ _ _ _ hb _ _ hy hne
                    | dict _ =>
                        rw [hpay] at hy
                        dsimp only at hy ⊢
                        by_cases hp : ctx.dialect == .python
                        · simp only [hp, if_pos] at hy ⊢
                          exact ihS _ hctx _ _ _ (by simp [nextDriver, controlCovered, hb]) _ _ hy hne
                        · simp only [hp, if_neg] at hy ⊢
                          exact ihRef _ hctx _ _ _ _ _ _ _ hb _ _ hy hne
                    | list _ | tuple _ =>
                        rw [hpay] at hy
                        dsimp only at hy ⊢
                        exact ihRef _ hctx _ _ _ _ _ _ _ hb _ _ hy hne
                | _ =>
                    dsimp only at hy ⊢
                    cases hit : Val.iterable _ with
                    | none => rw [hit] at hy; exact hy
                    | some vs =>
                        rw [hit] at hy
                        exact ihR _ hctx _ _ _ _ _ hb _ _ hy hne
      · intro ctx hctx h ρ x vs bdy hfree h' c hy hne
        cases vs with
        | nil => exact hy
        | cons v vs =>
            simp only [execFor] at hy ⊢
            rcases hA : execStmt ctx k h (ρ.set x v) bdy with ⟨h₁, c₁⟩
            rw [hA] at hy
            cases c₁ <;> first
              | (cases hy; exact absurd rfl hne)
              | (rw [ihS _ hctx _ _ _ hfree _ _ hA (by simp)]
                 first
                   | exact hy
                   | exact ihR _ hctx _ _ _ _ _ hfree _ _ hy hne)
      · -- Live iteration over a boxed container. Same shape as `execFor`, but the
        -- sequence is re-read from the payload each step instead of being carried.
        intro ctx hctx h ρ x r i ver bdy hfree h' c hy hne
        simp only [execForRef] at hy ⊢
        cases hpay : h.payload r with
        | none => simp only [hpay] at hy; exact hy
        | list vs =>
            simp only [hpay] at hy ⊢
            cases hidx : vs[i]? with
            | none => simp only [hidx] at hy; exact hy
            | some v =>
                simp only [hidx] at hy ⊢
                rcases hA : execStmt ctx k h (ρ.set x v) bdy with ⟨h₁, c₁⟩
                rw [hA] at hy
                cases c₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihS _ hctx _ _ _ hfree _ _ hA (by simp)]
                     first
                       | exact hy
                       | exact ihRef _ hctx _ _ _ _ _ _ _ hfree _ _ hy hne)
        | tuple vs =>
            simp only [hpay] at hy ⊢
            cases hidx : vs[i]? with
            | none => simp only [hidx] at hy; exact hy
            | some v =>
                simp only [hidx] at hy ⊢
                rcases hA : execStmt ctx k h (ρ.set x v) bdy with ⟨h₁, c₁⟩
                rw [hA] at hy
                cases c₁ <;> first
                  | (cases hy; exact absurd rfl hne)
                  | (rw [ihS _ hctx _ _ _ hfree _ _ hA (by simp)]
                     first
                       | exact hy
                       | exact ihRef _ hctx _ _ _ _ _ _ _ hfree _ _ hy hne)
        | dict kvs =>
            simp only [hpay] at hy ⊢
            by_cases hv : ((h.get r).elim 0 (·.version)) != ver
            · simp only [hv, if_pos] at hy ⊢; exact hy
            · simp only [hv, if_neg] at hy ⊢
              cases hidx : kvs[i]? with
              | none => simp only [hidx] at hy; exact hy
              | some kv =>
                  obtain ⟨kk, _⟩ := kv
                  simp only [hidx] at hy ⊢
                  rcases hA : execStmt ctx k h (ρ.set x kk) bdy with ⟨h₁, c₁⟩
                  rw [hA] at hy
                  cases c₁ <;> first
                    | (cases hy; exact absurd rfl hne)
                    | (rw [ihS _ hctx _ _ _ hfree _ _ hA (by simp)]
                       first
                         | exact hy
                         | exact ihRef _ hctx _ _ _ _ _ _ _ hfree _ _ hy hne)


/-- The suffix scanner in `Ctx.resolve` only ever returns a function drawn from the list it
scanned, or the accumulator it started with. -/
private theorem resolve_go_mem (sfx : String) :
    ∀ (ps : FuncTable) (acc : Option Func) (f : Func),
      Ctx.resolve.go sfx ps acc = some f → (∃ p ∈ ps, p.2 = f) ∨ acc = some f := by
  intro ps
  induction ps with
  | nil => intro acc f hg; right; simpa [Ctx.resolve.go] using hg
  | cons p ps ih =>
      obtain ⟨kk, ff⟩ := p
      intro acc f hg
      cases acc with
      | none =>
          simp only [Ctx.resolve.go] at hg
          split at hg
          · rcases ih _ _ hg with ⟨q, hq, hq2⟩ | hacc
            · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hq2⟩
            · exact Or.inl ⟨(kk, ff), List.mem_cons_self, by simpa using hacc⟩
          · rcases ih _ _ hg with ⟨q, hq, hq2⟩ | hacc
            · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hq2⟩
            · simp at hacc
      | some g =>
          simp only [Ctx.resolve.go] at hg
          split at hg
          · simp at hg
          · rcases ih _ _ hg with ⟨q, hq, hq2⟩ | hacc
            · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hq2⟩
            · exact Or.inr hacc

/-- Binding a class receiver changes the calling convention and preserves the body. -/
private theorem bindClassReceiver_body {fn bound : Func} {receiver : String}
    (h : fn.bindClassReceiver = some (bound, receiver)) : bound.body = fn.body := by
  unfold Func.bindClassReceiver at h
  repeat' split at h
  all_goals cases h <;> rfl

/-- The modelled external-base methods (`ExternalMethods.lean`) use no `tryFinally`. -/
theorem externalMethod_tfFree {n : String} {fn : Func} (h : externalMethod n = some fn) :
    tfFreeS fn.body = true := by
  have hmem := List.mem_of_find?_eq_some h
  have hall : ∀ f ∈ ExternalMethods.all, tfFreeS f.body = true := by decide
  exact hall fn hmem

/-- The table-wide condition implies the resolution-wide one: if no function in the table
uses `tryFinally`, then neither does anything the interpreter can reach. -/
theorem tfFree_of_table {ctx : Ctx}
    (hT : ∀ p ∈ ctx.table, tfFreeS p.2.body = true) : TFFreeCtx ctx := by
  have hres : ∀ n fn, ctx.resolve n = some fn → tfFreeS fn.body = true := by
    intro n fn hr
    rw [Ctx.resolve] at hr
    split at hr
    · rename_i a f hfind
      have hmem := List.mem_of_find?_eq_some hfind
      have : f = fn := by simpa using hr
      exact this ▸ hT (a, f) hmem
    · split at hr
      · unfold resolveBoundMethod at hr
        dsimp only at hr
        repeat' split at hr
        all_goals cases hr <;> rfl
      · split at hr
        · exact externalMethod_tfFree hr
        · split at hr
          · unfold resolveClassBound at hr
            obtain ⟨bound, hb, heq⟩ := Option.map_eq_some_iff.mp hr
            obtain ⟨entry, he, hbind⟩ := Option.bind_eq_some_iff.mp hb
            have hbody := bindClassReceiver_body hbind
            cases heq
            rw [hbody]
            exact hT entry (List.mem_of_find?_eq_some he)
          · rcases resolve_go_mem _ _ _ _ hr with ⟨q, hq, hq2⟩ | hacc
            · exact hq2 ▸ hT q hq
            · simp at hacc
  refine ⟨hres, ?_⟩
  intro c m fn hr
  rw [Ctx.resolveMethod] at hr
  split at hr
  · rename_i f hprivate
    have hp : Iteration.resolveMethod c m = some f := by
      split at hprivate
      · exact hprivate
      · cases hprivate
    cases hr
    exact iterationMethod_tfFree hp
  · split at hr
    · have hlookup (name : String) (h : ctx.methodFunc name = some fn) :
          tfFreeS fn.body = true := by
        unfold Ctx.methodFunc at h
        split at h
        · rename_i a f he
          have hm := List.mem_of_find?_eq_some he
          cases h
          exact hT _ hm
        · split at h
          · exact externalMethod_tfFree h
          · cases h
      split at hr
      all_goals first | exact hlookup _ hr | cases hr
    · split at hr
      · rename_i a f rest hfilt
        have hmem : (a, f) ∈ ctx.table.filter
            (fun p => strEndsWith (stripSig p.1) ("." ++ c ++ "." ++ m)) := by
          rw [hfilt]; exact List.mem_cons_self
        have : f = fn := by simpa using hr
        exact this ▸ hT (a, f) (List.mem_filter.mp hmem).1
      · split at hr
        · cases hr
        · exact hres m fn hr

/-! ## Public statements

The older entry points retain their syntactic premises for existing generated code.
The unrestricted `_all` versions below establish the same results without them. -/

/-- Raising the budget by one cannot change an expression result that did not run out of
fuel. -/
theorem evalExpr_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {ρ : Env} {e : Expr} {r : EResult}
    (he : evalExpr ctx k h ρ e = (h', r)) (hne : r ≠ .outOfFuel) :
    evalExpr ctx (k+1) h ρ e = (h', r) :=
  (fuelStep k).1 ctx (coveredCtx_all ctx) h ρ e h' r he hne

/-- `applyFunc` version. -/
theorem applyFunc_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {fn : Func} (hfn : tfFreeS fn.body = true) {self? : Option Val} {vs : List Val}
    {kws : List (String × Val)}
    {r : EResult} (he : applyFunc ctx k h fn self? vs kws = (h', r))
    (hne : r ≠ .outOfFuel) :
    applyFunc ctx (k+1) h fn self? vs kws = (h', r) :=
  (fuelStep k).2.1 ctx (coveredCtx_all ctx) h fn (controlCovered_all fn.body) self? vs kws h' r he hne

/-- `applyClosure` version. -/
theorem applyClosure_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {fn : Func} (hfn : tfFreeS fn.body = true) {cap : List (String × Val)}
    {vs : List Val} {kws : List (String × Val)} {r : EResult}
    (he : applyClosure ctx k h fn cap vs kws = (h', r)) (hne : r ≠ .outOfFuel) :
    applyClosure ctx (k+1) h fn cap vs kws = (h', r) :=
  (fuelStep k).2.2.1 ctx (coveredCtx_all ctx) h fn (controlCovered_all fn.body) cap vs kws h' r he hne

/-- `evalList` version. Its "out of fuel" is spelled `Sum.inl EResult.outOfFuel`, since the
function returns `Sum EResult (List Val × List (String × Val))`. -/
theorem evalList_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {ρ : Env} {es : List Expr} {r : Sum EResult (List Val × List (String × Val))}
    (he : evalList ctx k h ρ es = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalList ctx (k+1) h ρ es = (h', r) :=
  (fuelStep k).2.2.2.1 ctx (coveredCtx_all ctx) h ρ es h' r he hne

/-- `evalPairs` version, same `Sum.inl EResult.outOfFuel` spelling. -/
theorem evalPairs_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {ρ : Env} {ps : List (Expr × Expr)} {r : Sum EResult (List (Val × Val))}
    (he : evalPairs ctx k h ρ ps = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalPairs ctx (k+1) h ρ ps = (h', r) :=
  (fuelStep k).2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ ps h' r he hne

/-- `execStmt` version. Its "out of fuel" is `Ctl.outOfFuel`, a constructor of `Ctl`
rather than of `EResult`. -/
theorem execStmt_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {ρ : Env} {st : Stmt} (hst : tfFreeS st = true) {c : Ctl}
    (he : execStmt ctx k h ρ st = (h', c)) (hne : c ≠ .outOfFuel) :
    execStmt ctx (k+1) h ρ st = (h', c) :=
  (fuelStep k).2.2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ st (controlCovered_all st) h' c he hne

/-- `execFor` version, also with `Ctl.outOfFuel`. -/
theorem execFor_fuel_succ {ctx : Ctx} (hctx : TFFreeCtx ctx) {k : Nat} {h h' : Heap}
    {ρ : Env} {x : String} {vs : List Val} {body : Stmt} (hb : tfFreeS body = true)
    {c : Ctl} (he : execFor ctx k h ρ x vs body = (h', c)) (hne : c ≠ .outOfFuel) :
    execFor ctx (k+1) h ρ x vs body = (h', c) :=
  (fuelStep k).2.2.2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ x vs body (controlCovered_all body) h' c he hne

/-- **Fuel monotonicity for expressions**: any larger budget gives the same heap and the
same result. -/
theorem evalExpr_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {ρ : Env} {e : Expr} {r : EResult} (hk : k ≤ k')
    (he : evalExpr ctx k h ρ e = (h', r)) (hne : r ≠ .outOfFuel) :
    evalExpr ctx k' h ρ e = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalExpr_fuel_succ hctx ih hne

/-- `applyFunc`, any larger budget. -/
theorem applyFunc_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {fn : Func} (hfn : tfFreeS fn.body = true) {self? : Option Val} {vs : List Val}
    {kws : List (String × Val)}
    {r : EResult} (hk : k ≤ k') (he : applyFunc ctx k h fn self? vs kws = (h', r))
    (hne : r ≠ .outOfFuel) : applyFunc ctx k' h fn self? vs kws = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact applyFunc_fuel_succ hctx hfn ih hne

/-- `applyClosure`, any larger budget. -/
theorem applyClosure_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat}
    {h h' : Heap} {fn : Func} (hfn : tfFreeS fn.body = true)
    {cap : List (String × Val)} {vs : List Val} {kws : List (String × Val)}
    {r : EResult} (hk : k ≤ k')
    (he : applyClosure ctx k h fn cap vs kws = (h', r)) (hne : r ≠ .outOfFuel) :
    applyClosure ctx k' h fn cap vs kws = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact applyClosure_fuel_succ hctx hfn ih hne

/-- `evalList`, any larger budget. -/
theorem evalList_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {ρ : Env} {es : List Expr} {r : Sum EResult (List Val × List (String × Val))} (hk : k ≤ k')
    (he : evalList ctx k h ρ es = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalList ctx k' h ρ es = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalList_fuel_succ hctx ih hne

/-- `evalPairs`, any larger budget. -/
theorem evalPairs_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {ρ : Env} {ps : List (Expr × Expr)} {r : Sum EResult (List (Val × Val))} (hk : k ≤ k')
    (he : evalPairs ctx k h ρ ps = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalPairs ctx k' h ρ ps = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalPairs_fuel_succ hctx ih hne

/-- **Fuel monotonicity for statements**, any larger budget. -/
theorem execStmt_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {ρ : Env} {st : Stmt} (hst : tfFreeS st = true) {c : Ctl} (hk : k ≤ k')
    (he : execStmt ctx k h ρ st = (h', c)) (hne : c ≠ .outOfFuel) :
    execStmt ctx k' h ρ st = (h', c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact execStmt_fuel_succ hctx hst ih hne

/-- `execFor`, any larger budget. -/
theorem execFor_fuel_mono {ctx : Ctx} (hctx : TFFreeCtx ctx) {k k' : Nat} {h h' : Heap}
    {ρ : Env} {x : String} {vs : List Val} {body : Stmt} (hb : tfFreeS body = true)
    {c : Ctl} (hk : k ≤ k') (he : execFor ctx k h ρ x vs body = (h', c))
    (hne : c ≠ .outOfFuel) : execFor ctx k' h ρ x vs body = (h', c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact execFor_fuel_succ hctx hb ih hne

/-! ## Unrestricted fuel monotonicity

These entry points also cover `tryFinally`; no syntactic exclusions are required. -/

/-- Raising the budget by one cannot change an expression result that did not run out of
fuel. -/
theorem evalExpr_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {ρ : Env} {e : Expr} {r : EResult}
    (he : evalExpr ctx k h ρ e = (h', r)) (hne : r ≠ .outOfFuel) :
    evalExpr ctx (k+1) h ρ e = (h', r) :=
  (fuelStep k).1 ctx (coveredCtx_all ctx) h ρ e h' r he hne

/-- `applyFunc` version. -/
theorem applyFunc_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {fn : Func} {self? : Option Val} {vs : List Val}
    {kws : List (String × Val)}
    {r : EResult} (he : applyFunc ctx k h fn self? vs kws = (h', r))
    (hne : r ≠ .outOfFuel) :
    applyFunc ctx (k+1) h fn self? vs kws = (h', r) :=
  (fuelStep k).2.1 ctx (coveredCtx_all ctx) h fn (controlCovered_all fn.body) self? vs kws h' r he hne

/-- `applyClosure` version. -/
theorem applyClosure_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {fn : Func} {cap : List (String × Val)}
    {vs : List Val} {kws : List (String × Val)} {r : EResult}
    (he : applyClosure ctx k h fn cap vs kws = (h', r)) (hne : r ≠ .outOfFuel) :
    applyClosure ctx (k+1) h fn cap vs kws = (h', r) :=
  (fuelStep k).2.2.1 ctx (coveredCtx_all ctx) h fn (controlCovered_all fn.body) cap vs kws h' r he hne

/-- `evalList` version. Its "out of fuel" is spelled `Sum.inl EResult.outOfFuel`, since the
function returns `Sum EResult (List Val × List (String × Val))`. -/
theorem evalList_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {ρ : Env} {es : List Expr} {r : Sum EResult (List Val × List (String × Val))}
    (he : evalList ctx k h ρ es = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalList ctx (k+1) h ρ es = (h', r) :=
  (fuelStep k).2.2.2.1 ctx (coveredCtx_all ctx) h ρ es h' r he hne

/-- `evalPairs` version, same `Sum.inl EResult.outOfFuel` spelling. -/
theorem evalPairs_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {ρ : Env} {ps : List (Expr × Expr)} {r : Sum EResult (List (Val × Val))}
    (he : evalPairs ctx k h ρ ps = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalPairs ctx (k+1) h ρ ps = (h', r) :=
  (fuelStep k).2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ ps h' r he hne

/-- `execStmt` version. Its "out of fuel" is `Ctl.outOfFuel`, a constructor of `Ctl`
rather than of `EResult`. -/
theorem execStmt_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {ρ : Env} {st : Stmt} {c : Ctl}
    (he : execStmt ctx k h ρ st = (h', c)) (hne : c ≠ .outOfFuel) :
    execStmt ctx (k+1) h ρ st = (h', c) :=
  (fuelStep k).2.2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ st (controlCovered_all st) h' c he hne

/-- `execFor` version, also with `Ctl.outOfFuel`. -/
theorem execForRef_fuel_succ {ctx : Ctx} {k : Nat} {h h' : Heap} {ρ : Env} {x : String}
    {r : Ref} {i ver : Nat} {body : Stmt} {c : Ctl}
    (he : execForRef ctx k h ρ x r i ver body = (h', c)) (hne : c ≠ .outOfFuel) :
    execForRef ctx (k+1) h ρ x r i ver body = (h', c) :=
  (fuelStep k).2.2.2.2.2.2.2 ctx (coveredCtx_all ctx) h ρ x r i ver body
    (controlCovered_all body) h' c he hne

/-- `execFor` version, also with `Ctl.outOfFuel`. -/
theorem execFor_fuel_succ_all {ctx : Ctx} {k : Nat} {h h' : Heap}
    {ρ : Env} {x : String} {vs : List Val} {body : Stmt} {c : Ctl} (he : execFor ctx k h ρ x vs body = (h', c)) (hne : c ≠ .outOfFuel) :
    execFor ctx (k+1) h ρ x vs body = (h', c) :=
  (fuelStep k).2.2.2.2.2.2.1 ctx (coveredCtx_all ctx) h ρ x vs body (controlCovered_all body) h' c he hne

/-- **Fuel monotonicity for expressions**: any larger budget gives the same heap and the
same result. -/
theorem evalExpr_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {ρ : Env} {e : Expr} {r : EResult} (hk : k ≤ k')
    (he : evalExpr ctx k h ρ e = (h', r)) (hne : r ≠ .outOfFuel) :
    evalExpr ctx k' h ρ e = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalExpr_fuel_succ_all ih hne

/-- `applyFunc`, any larger budget. -/
theorem applyFunc_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {fn : Func} {self? : Option Val} {vs : List Val}
    {kws : List (String × Val)}
    {r : EResult} (hk : k ≤ k') (he : applyFunc ctx k h fn self? vs kws = (h', r))
    (hne : r ≠ .outOfFuel) : applyFunc ctx k' h fn self? vs kws = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact applyFunc_fuel_succ_all ih hne

/-- `applyClosure`, any larger budget. -/
theorem applyClosure_fuel_mono_all {ctx : Ctx} {k k' : Nat}
    {h h' : Heap} {fn : Func} {cap : List (String × Val)} {vs : List Val} {kws : List (String × Val)}
    {r : EResult} (hk : k ≤ k')
    (he : applyClosure ctx k h fn cap vs kws = (h', r)) (hne : r ≠ .outOfFuel) :
    applyClosure ctx k' h fn cap vs kws = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact applyClosure_fuel_succ_all ih hne

/-- `evalList`, any larger budget. -/
theorem evalList_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {ρ : Env} {es : List Expr} {r : Sum EResult (List Val × List (String × Val))} (hk : k ≤ k')
    (he : evalList ctx k h ρ es = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalList ctx k' h ρ es = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalList_fuel_succ_all ih hne

/-- `evalPairs`, any larger budget. -/
theorem evalPairs_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {ρ : Env} {ps : List (Expr × Expr)} {r : Sum EResult (List (Val × Val))} (hk : k ≤ k')
    (he : evalPairs ctx k h ρ ps = (h', r)) (hne : r ≠ .inl .outOfFuel) :
    evalPairs ctx k' h ρ ps = (h', r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact evalPairs_fuel_succ_all ih hne

/-- **Fuel monotonicity for statements**, any larger budget. -/
theorem execStmt_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {ρ : Env} {st : Stmt} {c : Ctl} (hk : k ≤ k')
    (he : execStmt ctx k h ρ st = (h', c)) (hne : c ≠ .outOfFuel) :
    execStmt ctx k' h ρ st = (h', c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact execStmt_fuel_succ_all ih hne

/-- `execFor`, any larger budget. -/
theorem execFor_fuel_mono_all {ctx : Ctx} {k k' : Nat} {h h' : Heap}
    {ρ : Env} {x : String} {vs : List Val} {body : Stmt} {c : Ctl} (hk : k ≤ k') (he : execFor ctx k h ρ x vs body = (h', c))
    (hne : c ≠ .outOfFuel) : execFor ctx k' h ρ x vs body = (h', c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact he
  | succ n ih => exact execFor_fuel_succ_all ih hne

/-! ## Reachability form of the side condition

Roadmap item 2.2 asked for a transport whose side condition is stated over the bodies a
run actually *reaches*, so that a law about a call into `try/finally`-heavy code does not
pay for the whole table. Two facts fix its shape, and both are checked here rather than
argued:

* The syntactic side condition has no content left to restrict. The simultaneous
  induction carries `controlCovered`, every statement satisfies it
  (`controlCovered_all`), and the `_all` theorems above take no premise about any body,
  reached or unreached. A `tryFinally` premise restricted to the reached bodies would be
  a hypothesis the proof never uses; it is not stated.
* The only premise the transport still has is about the run itself: it completed at the
  smaller budget. Nothing about the context, the table, or any body is assumed.

So the reachability form is the transport as an equation about **one run** with that
single premise. `applyFunc_fuel_mono_of_defined` is what `scripts/synth_specs.py`
transports through. For the conformance family the premise is a consequence of the law
and the recorded outcome (`SpecsGen.Basis.lawConform_defined`): the recorded result came
from the source runtime and is never `outOfFuel`, and the law says the interpreter
reproduced it, so the run completed. The generated proof therefore evaluates each case
once in the kernel, not twice.

What a run reaches is paid for in kernel *evaluation*, not in the transport. Measured on
Click (2026-10-10): a bare builtin name (`repr(x)`, `len(x)`) misses `Ctx.resolve`'s
exact lookup and scans every table key by suffix, and each suffix test used to decode a
UTF-8 key through well-founded recursion — about 40 MB of kernel state per key, 24 GB
over the Click table. That is the cost the roadmap attributed to the side condition; it
is now paid in bytes (`strEndsWith` in `Semantics.lean`), roughly eight times cheaper. -/

/-- The transport as an equation about one run: the only side condition is that this run
completed. No property of the context, of the table, or of any body is assumed. -/
theorem applyFunc_fuel_mono_of_defined {ctx : Ctx} {k k' : Nat} {h : Heap} {fn : Func}
    {self? : Option Val} {vs : List Val} {kws : List (String × Val)} (hk : k ≤ k')
    (hne : (applyFunc ctx k h fn self? vs kws).2 ≠ .outOfFuel) :
    applyFunc ctx k' h fn self? vs kws = applyFunc ctx k h fn self? vs kws :=
  applyFunc_fuel_mono_all hk rfl hne

/-- `applyClosure` version. -/
theorem applyClosure_fuel_mono_of_defined {ctx : Ctx} {k k' : Nat} {h : Heap} {fn : Func}
    {cap : List (String × Val)} {vs : List Val} {kws : List (String × Val)} (hk : k ≤ k')
    (hne : (applyClosure ctx k h fn cap vs kws).2 ≠ .outOfFuel) :
    applyClosure ctx k' h fn cap vs kws = applyClosure ctx k h fn cap vs kws :=
  applyClosure_fuel_mono_all hk rfl hne

/-! ## Incomplete execution is never masked by a finalizer -/

def cexCtx : Ctx := { dialect := .python, table := [], globals := 0 }
def cexHeap : Heap := [{ cls := "<module>", fields := [], captured := [] }]

/-- `try: x = 1; x = 2 finally: return x`, formerly a fuel-monotonicity counterexample. -/
def cexStmt : Stmt :=
  .tryFinally
    (.seq (.setGlobal "x" (.lit (.int 1)))
      (.seq (.setGlobal "x" (.lit (.int 2))) .skip))
    (.ret (.name "x"))

/-- The incomplete body remains out of fuel; only a complete body reaches the finalizer. -/
theorem tryFinally_preserves_incomplete :
    (execStmt cexCtx 4 cexHeap [] cexStmt).2 = .outOfFuel ∧
    (execStmt cexCtx 5 cexHeap [] cexStmt).2 = .ret (.int 2) [] :=
  ⟨rfl, rfl⟩

/-- No statement constructors are excluded by the unrestricted theorems. -/
def fuelMonoExclusions : List String := []

-- Axiom audit: these must list only `propext`, `Classical.choice`, `Quot.sound`.
#print axioms evalExpr_fuel_mono
#print axioms applyFunc_fuel_mono
#print axioms applyClosure_fuel_mono
#print axioms evalList_fuel_mono
#print axioms evalPairs_fuel_mono
#print axioms execStmt_fuel_mono
#print axioms execFor_fuel_mono
#print axioms tfFree_of_table
#print axioms tryFinally_preserves_incomplete
#print axioms execStmt_fuel_mono_all
#print axioms applyFunc_fuel_mono_all
#print axioms applyFunc_fuel_mono_of_defined

end Autoform.Core
