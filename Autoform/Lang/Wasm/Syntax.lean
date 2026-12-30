import Std

/-!
# WebAssembly: a second intermediate representation beside the CPG core

The CPG route (`Autoform.Lang.Core`) keeps source structure and refuses undefined
behaviour as named holes. This IR takes the other road: a production compiler (clang,
`--target=wasm64`, so the data model stays LP64 like the CPG export) lowers C to Wasm, and
this file gives that Wasm a small executable semantics. The two IRs are independent
translations of the same function; where both produce a value and the values differ, at
least one of them is a silent wrong answer, which is the failure no coverage number counts.

What is trusted here and what is not:
* clang's C-to-Wasm lowering is NOT verified. It resolves undefined behaviour silently,
  which is exactly why this IR is a cross-check and never a replacement for the core.
* `scripts/formalize_wasm.py` decodes the binary and applies relocations; it is
  outside the kernel, as the SLEIGH lifter is for `Autoform.PCode`.
* Floating-point arithmetic, SIMD, threads, exceptions, reference types beyond
  `call_indirect` and most imports are not modelled: they are `Instr.hole`, or a run-time
  `.hole` outcome, never a guessed value.
-/

namespace Autoform.Wasm

inductive ValType where
  | i32 | i64 | f32 | f64
  deriving Repr, Inhabited, DecidableEq, BEq

/-- Integers and floats are carried as their unsigned bit patterns. Floats are moved
(load, store, const, reinterpret) but no float arithmetic is modelled. -/
inductive Val where
  | i32 (bits : Nat)
  | i64 (bits : Nat)
  | f32 (bits : Nat)
  | f64 (bits : Nat)
  deriving Repr, Inhabited, DecidableEq, BEq

def Val.default : ValType → Val
  | .i32 => .i32 0 | .i64 => .i64 0 | .f32 => .f32 0 | .f64 => .f64 0

/-- Parameter and result counts of a structured block (multi-value is allowed). -/
structure BlockType where
  params : Nat := 0
  results : Nat := 0
  deriving Repr, Inhabited, DecidableEq

/-- A memory access: byte width, signedness of a narrow load, static offset, and the
type of the value on the operand stack. -/
structure MemArg where
  ty : ValType
  bytes : Nat
  signed : Bool := false
  offset : Nat := 0
  deriving Repr, Inhabited, DecidableEq

inductive Instr where
  | unreachable
  | nop
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | if_ (bt : BlockType) (thn els : List Instr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | brTable (targets : List Nat) (default : Nat)
  | return_
  | call (func : Nat)
  | callIndirect (typeIdx : Nat)
  | drop
  | select
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | globalGet (idx : Nat)
  | globalSet (idx : Nat)
  | load (m : MemArg)
  | store (m : MemArg)
  | memorySize
  | memoryGrow
  | memoryCopy
  | memoryFill
  | const (v : Val)
  /-- A numeric instruction by its text-format name, e.g. `i64.add`, `i32.wrap_i64`. -/
  | num (op : String)
  /-- An instruction the decoder recognised but this semantics does not model. -/
  | hole (reason : String)
  deriving Repr, Inhabited

structure FuncType where
  params : List ValType
  results : List ValType
  deriving Repr, Inhabited, DecidableEq

/-- A function of the module's index space. An import has no body; calling it is a
hole unless the semantics models that import (see `Semantics.callImport`). -/
structure Func where
  name : String
  type : FuncType
  locals : List ValType := []
  body : List Instr := []
  importName : Option String := none
  deriving Repr, Inhabited

structure DataSegment where
  offset : Nat
  bytes : List Nat
  deriving Repr, Inhabited

structure Module where
  /-- Where the C source came from and how it was compiled; provenance only. -/
  origin : String := ""
  memory64 : Bool := true
  types : List FuncType := []
  funcs : List Func := []
  globals : List Val := []
  /-- Indirect-call table: slot `i` holds a function index or nothing (slot 0 is NULL). -/
  table : List (Option Nat) := []
  data : List DataSegment := []
  /-- Initial and maximum memory size in 64 KiB pages. -/
  pages : Nat := 1
  maxPages : Nat := 65536
  /-- Addresses below this are C's null page. Wasm itself does not trap there (address 0
  is ordinary memory), so an access below it is a hole: in C it was a null dereference,
  and reading whatever bytes sit at address 0 would be a silent wrong answer. -/
  nullGuard : Nat := 0
  deriving Repr, Inhabited

def pageSize : Nat := 65536

end Autoform.Wasm
