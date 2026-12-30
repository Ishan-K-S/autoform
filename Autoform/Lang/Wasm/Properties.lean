import Autoform.Lang.Wasm.Semantics

/-!
# Checks on the Wasm IR semantics

Each `#guard` fails the build if the semantics disagrees with the Wasm specification
on that case. The modules are written by hand in the shape clang emits at `-O0`.
-/

namespace Autoform.Wasm

def Result.ints : Result → Option (List Int)
  | .val vs => some (vs.map Val.asInt)
  | _ => none

def Result.trapReason : Result → Option String
  | .trap r => some r
  | _ => none

def Result.holeReason : Result → Option String
  | .hole r => some r
  | _ => none

def Result.exhausted : Result → Bool
  | .outOfFuel => true
  | _ => false

private def t64 (ps rs : Nat) : FuncType := ⟨List.replicate ps .i64, List.replicate rs .i64⟩
private def t32 (ps rs : Nat) : FuncType := ⟨List.replicate ps .i32, List.replicate rs .i32⟩

/-- `long fact(long n) { long a = 1; while (n) { a *= n; n--; } return a; }` -/
private def fact : Func :=
  { name := "fact", type := t64 1 1, locals := [.i64],
    body := [.const (.i64 1), .localSet 1,
             .block {} [.loop {} [
               .localGet 0, .num "i64.eqz", .brIf 1,
               .localGet 1, .localGet 0, .num "i64.mul", .localSet 1,
               .localGet 0, .const (.i64 1), .num "i64.sub", .localSet 0,
               .br 0]],
             .localGet 1] }

private def inc : Func :=
  { name := "inc", type := t32 1 1, body := [.localGet 0, .const (.i32 1), .num "i32.add"] }

private def twice : Func :=
  { name := "twice", type := t32 1 1, body := [.localGet 0, .call 1, .call 1] }

private def divs : Func :=
  { name := "divs", type := t32 2 1, body := [.localGet 0, .localGet 1, .num "i32.div_s"] }

/-- `switch (x) { case 0: return 10; case 1: return 20; default: return 30; }` -/
private def sw : Func :=
  { name := "sw", type := t32 1 1,
    body := [.block {} [.block {} [.block {} [.localGet 0, .brTable [0, 1] 2],
               .const (.i32 10), .return_], .const (.i32 20), .return_],
             .const (.i32 30)] }

/-- Store a byte then read it back sign-extended: `*(signed char*)16 = x; return *(signed char*)16;` -/
private def sext : Func :=
  { name := "sext", type := ⟨[.i32], [.i32]⟩,
    body := [.const (.i64 16), .localGet 0, .store ⟨.i32, 1, false, 0⟩,
             .const (.i64 16), .load ⟨.i32, 1, true, 0⟩] }

private def oob : Func :=
  { name := "oob", type := t32 0 1, body := [.const (.i64 65535), .load ⟨.i32, 4, false, 0⟩] }

private def memcpyImport : Func := { name := "memcpy", type := t64 3 1, importName := some "env.memcpy" }
private def mallocImport : Func := { name := "malloc", type := t64 1 1, importName := some "env.malloc" }

private def overlap : Func :=
  { name := "overlap", type := t64 0 1,
    body := [.const (.i64 8), .const (.i64 4), .const (.i64 8), .call 6] }

private def disjoint : Func :=
  { name := "disjoint", type := ⟨[], [.i32]⟩,
    body := [.const (.i64 100), .const (.i32 77), .store ⟨.i32, 1, false, 0⟩,
             .const (.i64 200), .const (.i64 100), .const (.i64 1), .call 6, .drop,
             .const (.i64 200), .load ⟨.i32, 1, false, 0⟩] }

private def usesMalloc : Func :=
  { name := "usesMalloc", type := t64 0 1, body := [.const (.i64 16), .call 7] }

private def spin : Func :=
  { name := "spin", type := t32 0 0, body := [.loop {} [.br 0]] }

private def indirect (slot : Nat) (ty : Nat) : Func :=
  { name := s!"indirect{slot}_{ty}", type := t32 0 1,
    body := [.const (.i32 41), .const (.i32 slot), .callIndirect ty] }

private def shifts : Func :=
  { name := "shifts", type := t32 0 3,
    body := [.const (.i32 0xFFFFFFF0), .const (.i32 2), .num "i32.shr_s",
             .const (.i32 0x80000001), .const (.i32 1), .num "i32.rotl",
             .const (.i32 7), .const (.i32 33), .num "i32.shl"] }

private def floaty : Func :=
  { name := "floaty", type := t32 0 1,
    body := [.const (.f64 0), .const (.f64 0), .num "f64.add", .num "i32.trunc_f64_s"] }

private def sample : Module :=
  { types := [t32 1 1, t64 1 1],
    funcs := [fact, inc, twice, divs, sw, sext, memcpyImport, mallocImport, overlap,
              disjoint, usesMalloc, spin, oob, indirect 1 0, indirect 1 1, indirect 0 0,
              indirect 9 0, shifts, floaty],
    table := [none, some 1],
    pages := 1 }

private def guarded : Module := { sample with nullGuard := 1024 }

-- arithmetic and structured control
#guard (runFunc sample 1000 "fact" [5]).ints == some [120]
#guard (runFunc sample 10000 "fact" [20]).ints == some [2432902008176640000]
#guard (runFunc sample 100 "twice" [40]).ints == some [42]
#guard (runFunc sample 100 "twice" [2147483647]).ints == some [-2147483647]
#guard (runFunc sample 100 "sw" [0]).ints == some [10]
#guard (runFunc sample 100 "sw" [1]).ints == some [20]
#guard (runFunc sample 100 "sw" [7]).ints == some [30]
#guard (runFunc sample 100 "sw" [-1]).ints == some [30]
#guard (runFunc sample 100 "shifts" []).ints == some [-4, 3, 14]

-- C undefined behaviour that Wasm defines as a trap
#guard (runFunc sample 100 "divs" [7, 0]).trapReason == some "integer divide by zero"
#guard (runFunc sample 100 "divs" [-2147483648, -1]).trapReason == some "integer overflow"
#guard (runFunc sample 100 "divs" [-7, 2]).ints == some [-3]
#guard (runFunc sample 100 "oob" []).trapReason == some "out of bounds memory access"

-- memory
#guard (runFunc sample 100 "sext" [0x80]).ints == some [-128]
#guard (runFunc sample 100 "sext" [0x17F]).ints == some [127]
#guard (runFunc sample 100 "disjoint" []).ints == some [77]

-- what is not modelled is a hole, never a value
#guard (runFunc sample 100 "overlap" []).holeReason == some "memcpy:overlapping-ranges"
#guard (runFunc sample 100 "usesMalloc" []).holeReason == some "import:env.malloc"
#guard (runFunc sample 100 "floaty" []).holeReason == some "float:f64.add"
#guard (runFunc sample 100 "memcpy" [1, 2, 3]).holeReason == some "no-such-function:memcpy"

-- indirect calls: the table and the type are checked at run time
#guard (runFunc sample 100 "indirect1_0" []).ints == some [42]
#guard (runFunc sample 100 "indirect1_1" []).trapReason == some "indirect call type mismatch"
#guard (runFunc sample 100 "indirect0_0" []).trapReason == some "uninitialized element"
#guard (runFunc sample 100 "indirect9_0" []).trapReason == some "undefined element"

-- C's null page: ordinary memory to Wasm, a hole here when the guard is set
#guard (runFunc guarded 100 "sext" [1]).holeReason == some "null-page-access"
#guard (runFunc guarded 100 "disjoint" []).holeReason == some "null-page-access"
#guard (runFunc guarded 1000 "fact" [5]).ints == some [120]

-- divergence exhausts fuel; it is never reported as a result
#guard (runFunc sample 5000 "spin" []).exhausted

end Autoform.Wasm
