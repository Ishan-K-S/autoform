import Autoform.Lang.Core.Semantics

/-! # The name index agrees with the suffix scans

`Ctx.resolve`, `Ctx.resolveMethod` and `Ctx.classDefines` each scan the function table
for names ending in a dotted suffix. A `Ctx` may carry a precomputed `NameIndex` of its
table so that kernel-checked execution compares literal strings instead of decoding every
name (see `NameIndex`). This file proves that the index changes no answer: a `Ctx` whose
index is `NameIndex.build ctx.table` resolves exactly like the same `Ctx` without one.

The spec modules store their index as a literal with `name_index%`, which lives in
`Autoform/SpecsGen/NameIndexLiteral.lean`: it runs code at elaboration time (`unsafe`),
and the trusted semantics in this directory has none. -/

namespace Autoform.Core

theorem resolveSuffixIdx_build (n : String) (g : String × Func → List String)
    (t : FuncTable) (acc : Option Func) :
    resolveSuffixIdx n t (t.map fun p => (suffixStrs p.1, g p)) acc =
      Ctx.resolve.go ("." ++ n) t acc := by
  induction t generalizing acc with
  | nil => cases acc <;> rfl
  | cons p ps ih =>
    obtain ⟨k, f⟩ := p
    by_cases hc : (suffixStrs k).contains n = true <;>
      cases acc <;> simp [resolveSuffixIdx, Ctx.resolve.go, strEndsWith_dot, ih]

theorem filterMethodIdx_build (q : String) (g : String × Func → List String) (t : FuncTable) :
    filterMethodIdx q t (t.map fun p => (g p, suffixStrs (stripSig p.1))) =
      t.filter fun p => strEndsWith (stripSig p.1) ("." ++ q) := by
  simp only [strEndsWith_dot]
  induction t with
  | nil => rfl
  | cons p ps ih =>
    by_cases hc : (suffixStrs (stripSig p.1)).contains q = true
    · rw [List.map_cons, filterMethodIdx, if_pos hc, ih]; simp only [List.filter_cons, hc, ↓reduceIte]
    · rw [List.map_cons, filterMethodIdx, if_neg hc, ih]; simp only [List.filter_cons, hc, ↓reduceIte, Bool.false_eq_true]

/-- With its own table's index, `resolve` answers as it does without one. -/
theorem Ctx.resolve_nameIndex (ctx : Ctx) (n : String)
    (h : ctx.nameIndex = some (NameIndex.build ctx.table)) :
    ctx.resolve n = { ctx with nameIndex := none }.resolve n := by
  have he : ({ ctx with nameIndex := none } : Ctx).findExact n = ctx.findExact n := rfl
  simp only [Ctx.resolve, h, he, NameIndex.build, resolveSuffixIdx_build]

/-- With its own table's key codes, `resolve` answers as it does without them. -/
theorem Ctx.resolve_keyCodes (ctx : Ctx) (n : String)
    (h : ctx.keyCodes = some (ctx.table.map (strCode ·.1))) :
    ctx.resolve n = { ctx with keyCodes := none }.resolve n := by
  have he := ctx.findExact_keyCodes n h
  have he' : ({ ctx with keyCodes := none } : Ctx).findExact n = ctx.table.find? (·.1 == n) := rfl
  simp only [Ctx.resolve, he, he']

/-- With its own table's index, `resolveMethod` answers as it does without one. -/
theorem Ctx.resolveMethod_nameIndex (ctx : Ctx) (cls meth : String)
    (h : ctx.nameIndex = some (NameIndex.build ctx.table)) :
    ctx.resolveMethod cls meth = { ctx with nameIndex := none }.resolveMethod cls meth := by
  have hr := ctx.resolve_nameIndex meth h
  have hu : ({ ctx with nameIndex := none } : Ctx).usesClassMetadata cls =
      ctx.usesClassMetadata cls := rfl
  have hl : ({ ctx with nameIndex := none } : Ctx).classLookup cls meth =
      ctx.classLookup cls meth := rfl
  simp only [Ctx.resolveMethod, hu, hl, h, NameIndex.build, filterMethodIdx_build, hr,
    String.append_assoc]

/-- With its own table's index, `classDefines` answers as it does without one. -/
theorem Ctx.classDefines_nameIndex (ctx : Ctx) (cls meth : String)
    (h : ctx.nameIndex = some (NameIndex.build ctx.table)) :
    ctx.classDefines cls meth = { ctx with nameIndex := none }.classDefines cls meth := by
  have hm := ctx.resolveMethod_nameIndex cls meth h
  have hu : ({ ctx with nameIndex := none } : Ctx).usesClassMetadata cls =
      ctx.usesClassMetadata cls := rfl
  simp only [Ctx.classDefines, hu, h, hm, NameIndex.build, List.any_map, Function.comp_def,
    ← strEndsWith_dot, String.append_assoc]

section
private def demoTable : FuncTable :=
  [("m.py:<module>.A.get", { name := "m.py:<module>.A.get", params := [], body := .skip }),
   ("m.py:<module>.B.get", { name := "m.py:<module>.B.get", params := [], body := .skip }),
   ("m.py:<module>.solo", { name := "m.py:<module>.solo", params := [], body := .skip })]
private def demoIdx : NameIndex := NameIndex.build demoTable
private def demoCtx (i : Option NameIndex) : Ctx :=
  { dialect := .python, table := demoTable, nameIndex := i }
-- unique, ambiguous and missing suffixes, with and without the index
#guard ((demoCtx (some demoIdx)).resolve "solo").map (·.name) == some "m.py:<module>.solo"
#guard ((demoCtx none).resolve "solo").map (·.name) == some "m.py:<module>.solo"
#guard ((demoCtx (some demoIdx)).resolve "get").isNone
#guard ((demoCtx none).resolve "get").isNone
#guard ((demoCtx (some demoIdx)).resolve "len").isNone
#guard ((demoCtx (some demoIdx)).resolveMethod "B" "get").map (·.name) == some "m.py:<module>.B.get"
#guard (demoCtx (some demoIdx)).classDefines "A" "get"
#guard !(demoCtx (some demoIdx)).classDefines "A" "solo"
end

end Autoform.Core
