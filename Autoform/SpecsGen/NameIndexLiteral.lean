import Lean
import Autoform.Lang.Core.NameIndex

/-! # `name_index%`: a `NameIndex` stored as a literal

A spec module checks its theorems by kernel computation, so its `Ctx` carries the
table's `NameIndex` (see `Autoform/Lang/Core/NameIndex.lean`). Written as
`NameIndex.build P.table`, the kernel would rebuild that index inside every proof, and
rebuilding it decodes every name, which is the cost the index exists to avoid.
`name_index% t` evaluates `NameIndex.build t` once, when the file is elaborated, and
puts the result in the file as a literal.

The literal is correct by evaluation, not by a kernel proof. `Ctx.resolve_nameIndex`
and its siblings show that a correct index changes no answer. This file is outside
`Autoform/Lang/Core` on purpose: evaluating at elaboration time needs `unsafe`, and the
trusted semantics has none (`scripts/audit_all.py` checks). -/

namespace Autoform.Core

open Lean Elab Term Meta in
/-- `name_index% t` is the literal value of `NameIndex.build t`. -/
elab "name_index% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (some (Lean.mkConst ``FuncTable)))
  let built := mkApp (Lean.mkConst ``NameIndex.build) e
  let v ← unsafe Lean.Meta.evalExpr NameIndex (Lean.mkConst ``NameIndex) built
  return toExpr v

open Lean Elab Term Meta in
/-- `key_codes% t` is the literal value of `t.map (strCode ·.1)`, the `Ctx.keyCodes` /
`Program.keyCodes` of table `t`, evaluated once when the file is elaborated. Correct by
evaluation, like `name_index%`; `Ctx.resolve_keyCodes` shows a correct one changes no
answer. -/
elab "key_codes% " t:term : term => do
  let ty := mkApp (Lean.mkConst ``List [levelZero]) (Lean.mkConst ``Nat)
  let q ← `(List.map (fun (p : String × Func) => strCode p.1) ($t : FuncTable))
  let e ← instantiateMVars (← elabTermEnsuringType q (some ty))
  let v ← unsafe Lean.Meta.evalExpr (List Nat) ty e
  return toExpr v

section
private def demoTable : FuncTable :=
  [("m.py:<module>.A.get", { name := "m.py:<module>.A.get", params := [], body := .skip }),
   ("m.py:<module>.solo", { name := "m.py:<module>.solo", params := [], body := .skip })]
private def demoLiteral : NameIndex := name_index% demoTable
#guard demoLiteral == NameIndex.build demoTable
private def demoCodes : List Nat := key_codes% demoTable
#guard demoCodes == demoTable.map (strCode ·.1)
example : demoCodes.length = 2 := by decide +kernel
-- the coded lookup finds the same entries as `find?`, present and absent
#guard (({ dialect := .python, table := demoTable, keyCodes := some demoCodes : Ctx }).findExact "m.py:<module>.solo").map (·.1) ==
  (demoTable.find? (·.1 == "m.py:<module>.solo")).map (·.1)
#guard ({ dialect := .python, table := demoTable, keyCodes := some demoCodes : Ctx }).findExact "nope" |>.isNone
-- the literal really is a literal: the kernel reduces it without building anything
example : demoLiteral.length = 2 := by decide +kernel
end

end Autoform.Core
