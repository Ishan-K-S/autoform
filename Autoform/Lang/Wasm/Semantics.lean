import Autoform.Lang.Wasm.Syntax

/-!
# Executable small-step semantics for the Wasm IR

A machine with an explicit frame and label stack, so `step` is not recursive and all
recursion is the fuel loop `run`. This keeps fuel monotonicity a short proof (compare
`Autoform.PCode.run_stopped_mono`) instead of the size of `Autoform.FuelMono`.

The outcomes keep four things apart:
* `done` with the returned values;
* `trap`, which is defined Wasm behaviour (out-of-bounds access, division by zero,
  `unreachable`, a bad indirect call). C compiled by clang traps where the C program
  had undefined behaviour that Wasm happens to catch;
* `hole`, meaning this semantics does not model what happened next (a float operation,
  an unmodelled import, an ill-typed state that validation would have rejected);
* `outOfFuel`.
-/

namespace Autoform.Wasm

def mask (w x : Nat) : Nat := x % 2 ^ w

def toSigned (w x : Nat) : Int :=
  if x < 2 ^ (w - 1) then (x : Int) else (x : Int) - (2 ^ w : Nat)

def ofInt (w : Nat) (i : Int) : Nat := (i % ((2 ^ w : Nat) : Int)).toNat

def Val.ty : Val → ValType
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64

def Val.bits : Val → Nat
  | .i32 b | .i64 b | .f32 b | .f64 b => b

def Val.width : Val → Nat
  | .i32 _ => 32
  | .f32 _ => 32
  | .i64 _ => 64
  | .f64 _ => 64

/-- The value a C caller sees: the signed reading of an integer result. -/
def Val.asInt (v : Val) : Int := toSigned v.width v.bits

def Val.ofTy (t : ValType) (bits : Nat) : Val :=
  match t with
  | .i32 => .i32 (mask 32 bits) | .i64 => .i64 (mask 64 bits)
  | .f32 => .f32 (mask 32 bits) | .f64 => .f64 (mask 64 bits)

def Val.ofInt (t : ValType) (i : Int) : Val :=
  match t with
  | .i32 | .f32 => Val.ofTy t (Autoform.Wasm.ofInt 32 i)
  | .i64 | .f64 => Val.ofTy t (Autoform.Wasm.ofInt 64 i)

def boolVal (b : Bool) : Val := .i32 (if b then 1 else 0)

inductive Fault where
  | trap (reason : String)
  | hole (reason : String)
  deriving Repr, Inhabited, DecidableEq

/-! ## Integer arithmetic -/

def intOf (w n : Nat) : Val := if w = 32 then .i32 (mask 32 n) else .i64 (mask 64 n)

def popInt (w : Nat) : List Val → Except Fault (Nat × List Val)
  | .i32 a :: r => if w = 32 then .ok (a, r) else .error (.hole "invalid:operand-type")
  | .i64 a :: r => if w = 64 then .ok (a, r) else .error (.hole "invalid:operand-type")
  | _ => .error (.hole "invalid:operand-stack")

def countTrailing (w a : Nat) : Nat :=
  (List.range w).takeWhile (fun i => (a >>> i) % 2 == 0) |>.length

def popcount (w a : Nat) : Nat :=
  (List.range w).foldl (fun n i => n + (a >>> i) % 2) 0

def ibinop (w : Nat) (name : String) (a b : Nat) : Except Fault Nat :=
  let sa := toSigned w a
  let sb := toSigned w b
  match name with
  | "add" => .ok (mask w (a + b))
  | "sub" => .ok (ofInt w ((a : Int) - b))
  | "mul" => .ok (mask w (a * b))
  | "div_u" => if b = 0 then .error (.trap "integer divide by zero") else .ok (a / b)
  | "rem_u" => if b = 0 then .error (.trap "integer divide by zero") else .ok (a % b)
  | "div_s" =>
    if b = 0 then .error (.trap "integer divide by zero")
    else
      let q := Int.tdiv sa sb
      if q = ((2 ^ (w - 1) : Nat) : Int) then .error (.trap "integer overflow")
      else .ok (ofInt w q)
  | "rem_s" => if b = 0 then .error (.trap "integer divide by zero")
               else .ok (ofInt w (Int.tmod sa sb))
  | "and" => .ok (a &&& b)
  | "or" => .ok (a ||| b)
  | "xor" => .ok (a ^^^ b)
  | "shl" => .ok (mask w (a <<< (b % w)))
  | "shr_u" => .ok (a >>> (b % w))
  | "shr_s" => .ok (ofInt w (sa / ((2 ^ (b % w) : Nat) : Int)))
  | "rotl" => let k := b % w; .ok (mask w ((a <<< k) ||| (a >>> (w - k))))
  | "rotr" => let k := b % w; .ok (mask w ((a >>> k) ||| (a <<< (w - k))))
  | _ => .error (.hole s!"unsupported:i{w}.{name}")

def irelop (w : Nat) (name : String) (a b : Nat) : Option Bool :=
  let sa := toSigned w a
  let sb := toSigned w b
  match name with
  | "eq" => some (a == b) | "ne" => some (a != b)
  | "lt_u" => some (a < b) | "gt_u" => some (a > b)
  | "le_u" => some (a ≤ b) | "ge_u" => some (a ≥ b)
  | "lt_s" => some (sa < sb) | "gt_s" => some (sa > sb)
  | "le_s" => some (sa ≤ sb) | "ge_s" => some (sa ≥ sb)
  | _ => none

def iunop (w : Nat) (name : String) (a : Nat) : Option Nat :=
  match name with
  | "clz" => some (if a = 0 then w else w - (Nat.log2 a + 1))
  | "ctz" => some (if a = 0 then w else countTrailing w a)
  | "popcnt" => some (popcount w a)
  | "extend8_s" => some (ofInt w (toSigned 8 (a % 2 ^ 8)))
  | "extend16_s" => some (ofInt w (toSigned 16 (a % 2 ^ 16)))
  | "extend32_s" => if w = 64 then some (ofInt w (toSigned 32 (a % 2 ^ 32))) else none
  | _ => none

/-- Conversions between integer widths and bit-pattern reinterpretations. Every other
conversion involves float arithmetic and is a hole. -/
def convert (op : String) : List Val → Except Fault (List Val)
  | v :: r =>
    match op, v with
    | "i32.wrap_i64", .i64 a => .ok (.i32 (mask 32 a) :: r)
    | "i64.extend_i32_u", .i32 a => .ok (.i64 a :: r)
    | "i64.extend_i32_s", .i32 a => .ok (.i64 (ofInt 64 (toSigned 32 a)) :: r)
    | "i32.reinterpret_f32", .f32 a => .ok (.i32 a :: r)
    | "i64.reinterpret_f64", .f64 a => .ok (.i64 a :: r)
    | "f32.reinterpret_i32", .i32 a => .ok (.f32 a :: r)
    | "f64.reinterpret_i64", .i64 a => .ok (.f64 a :: r)
    | _, _ => .error (.hole s!"unsupported:{op}")
  | [] => .error (.hole "invalid:operand-stack")

def conversions : List String :=
  ["i32.wrap_i64", "i64.extend_i32_u", "i64.extend_i32_s", "i32.reinterpret_f32",
   "i64.reinterpret_f64", "f32.reinterpret_i32", "f64.reinterpret_i64"]

/-- A numeric instruction on the operand stack (top first). -/
def evalNum (op : String) (st : List Val) : Except Fault (List Val) := do
  if conversions.contains op then return ← convert op st
  let w ← match (op.take 4).toString with
    | "i32." => pure 32
    | "i64." => pure 64
    | _ => throw (.hole s!"float:{op}")
  let name := (op.drop 4).toString
  if name = "eqz" then
    let (a, r) ← popInt w st
    return boolVal (a = 0) :: r
  match iunop w name 0 with
  | some _ =>
    let (a, r) ← popInt w st
    match iunop w name a with
    | some n => return intOf w n :: r
    | none => throw (.hole s!"unsupported:{op}")
  | none =>
    let (b, r) ← popInt w st
    let (a, r) ← popInt w r
    match irelop w name a b with
    | some c => return boolVal c :: r
    | none => return intOf w (← ibinop w name a b) :: r

/-! ## Linear memory -/

/-- Byte-addressed and zero-initialised, as Wasm memory is. -/
abbrev Memory := Std.HashMap Nat Nat

def readLE (mem : Memory) (addr n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + mem.getD (addr + i) 0) 0

def writeLE (mem : Memory) (addr n v : Nat) : Memory :=
  (List.range n).foldl (fun m i => m.insert (addr + i) ((v >>> (8 * i)) % 256)) mem

def inBounds (pages addr n : Nat) : Bool := addr + n ≤ pages * pageSize

def copyBytes (mem : Memory) (dst src n : Nat) : Memory :=
  let bytes := (List.range n).map (fun i => mem.getD (src + i) 0)
  (bytes.zip (List.range n)).foldl (fun m (b, i) => m.insert (dst + i) b) mem

def fillBytes (mem : Memory) (dst n b : Nat) : Memory :=
  (List.range n).foldl (fun m i => m.insert (dst + i) b) mem

/-- Length of the NUL-terminated string at `addr`, scanning at most `limit` bytes. -/
def strlenFrom (mem : Memory) (addr : Nat) : Nat → Option Nat
  | 0 => none
  | limit + 1 => if mem.getD addr 0 = 0 then some 0
                 else (strlenFrom mem (addr + 1) limit).map (· + 1)

/-! ## Machine state -/

structure Label where
  /-- Values a branch to this label carries: block/if results, loop parameters. -/
  arity : Nat
  /-- Operand stack height (from the bottom) below the label's parameters. -/
  height : Nat
  onBranch : List Instr
  after : List Instr

structure Frame where
  func : Nat
  locals : List Val
  code : List Instr
  labels : List Label
  /-- Operand stack, top first. -/
  stack : List Val
  results : Nat

structure State where
  frames : List Frame
  mem : Memory
  pages : Nat
  globals : List Val

inductive Step where
  | cont (s : State)
  | finished (vals : List Val) (s : State)
  | trap (reason : String) (s : State)
  | hole (reason : String) (s : State)

def Step.ofFault (s : State) : Fault → Step
  | .trap r => .trap r s
  | .hole r => .hole r s

/-- The C library calls clang lowers to imports and that this semantics models, with C's
meaning on linear memory. Overlapping `memcpy` is undefined behaviour in C: a hole.
Every other import is a hole naming it. -/
def callImport (name : String) (args : List Val) (mem : Memory) (pages : Nat) :
    Except Fault (List Val × Memory) :=
  match name, args with
  | "env.memcpy", [d, s, n] =>
    let (d', s', n') := (d.bits, s.bits, n.bits)
    if !(inBounds pages d' n' && inBounds pages s' n') then .error (.trap "out of bounds memory access")
    else if n' > 0 && d' < s' + n' && s' < d' + n' then .error (.hole "memcpy:overlapping-ranges")
    else .ok ([d], copyBytes mem d' s' n')
  | "env.memmove", [d, s, n] =>
    if !(inBounds pages d.bits n.bits && inBounds pages s.bits n.bits) then
      .error (.trap "out of bounds memory access")
    else .ok ([d], copyBytes mem d.bits s.bits n.bits)
  | "env.memset", [d, c, n] =>
    if !inBounds pages d.bits n.bits then .error (.trap "out of bounds memory access")
    else .ok ([d], fillBytes mem d.bits n.bits (c.bits % 256))
  | "env.strlen", [p] =>
    match strlenFrom mem p.bits (pages * pageSize - p.bits) with
    | some n => .ok ([Val.ofTy p.ty n], mem)
    | none => .error (.trap "out of bounds memory access")
  | _, _ => .error (.hole s!"import:{name}")

def popAddr (m64 : Bool) : List Val → Except Fault (Nat × List Val)
  | .i64 a :: r => if m64 then .ok (a, r) else .error (.hole "invalid:address-type")
  | .i32 a :: r => if m64 then .error (.hole "invalid:address-type") else .ok (a, r)
  | _ => .error (.hole "invalid:operand-stack")

def addrVal (m64 : Bool) (n : Nat) : Val := if m64 then .i64 (mask 64 n) else .i32 (mask 32 n)

/-- Return from the top frame with its declared number of results. -/
def ret (s : State) (f : Frame) (callers : List Frame) : Step :=
  if f.stack.length < f.results then .hole "invalid:return-arity" s
  else
    let vals := f.stack.take f.results
    match callers with
    | [] => .finished vals.reverse { s with frames := [] }
    | c :: cs => .cont { s with frames := { c with stack := vals ++ c.stack } :: cs }

/-- Branch to label `d` of the top frame (whose operands are already popped). Depth
equal to the label count targets the function body itself, which is a return. -/
def branch (s : State) (f : Frame) (callers : List Frame) (d : Nat) : Step :=
  match f.labels[d]? with
  | some l =>
    if f.stack.length < l.height + l.arity then .hole "invalid:branch-arity" s
    else
      let vals := f.stack.take l.arity
      let base := f.stack.drop (f.stack.length - l.height)
      .cont { s with frames := { f with stack := vals ++ base, labels := f.labels.drop (d + 1),
                                        code := l.onBranch } :: callers }
  | none => if d = f.labels.length then ret s f callers else .hole "invalid:branch-depth" s

def popI32 : List Val → Option (Nat × List Val)
  | .i32 c :: r => some (c, r)
  | _ => none

/-- A table index: i32, or i64 for a 64-bit table (clang's wasm64 function pointers). -/
def popTableIndex : List Val → Option (Nat × List Val)
  | .i32 c :: r => some (c, r)
  | .i64 c :: r => some (c, r)
  | _ => none

def enter (s : State) (f : Frame) (callers : List Frame) (bt : BlockType) (body : List Instr)
    (stack : List Val) (arity : Nat) (onBranch after : List Instr) : Step :=
  if stack.length < bt.params then .hole "invalid:block-params" s
  else
    let l : Label := ⟨arity, stack.length - bt.params, onBranch, after⟩
    .cont { s with frames := { f with code := body, labels := l :: f.labels, stack := stack } :: callers }

def invoke (m : Module) (s : State) (f : Frame) (callers : List Frame) (fi : Nat)
    (stack : List Val) (rest : List Instr) : Step :=
  match m.funcs[fi]? with
  | none => .hole "invalid:function-index" s
  | some fn =>
    let n := fn.type.params.length
    if stack.length < n then .hole "invalid:call-arity" s
    else
      let args := (stack.take n).reverse
      let callerStack := stack.drop n
      if args.map Val.ty != fn.type.params then .hole "invalid:call-types" s
      else match fn.importName with
        | some name =>
          if m.nullGuard > 0 && (name == "env.memcpy" || name == "env.memmove" ||
              name == "env.memset" || name == "env.strlen") &&
              (args.take (if name == "env.memset" || name == "env.strlen" then 1 else 2)).any
                (fun v => v.bits < m.nullGuard) then .hole "null-page-access" s
          else
          match callImport name args s.mem s.pages with
          | .ok (results, mem') =>
            .cont { s with mem := mem',
                           frames := { f with code := rest, stack := results.reverse ++ callerStack } :: callers }
          | .error e => Step.ofFault s e
        | none =>
          let callee : Frame := ⟨fi, args ++ fn.locals.map Val.default, fn.body, [], [],
                                 fn.type.results.length⟩
          .cont { s with frames := callee :: { f with code := rest, stack := callerStack } :: callers }

def exec (m : Module) (s : State) (f : Frame) (callers : List Frame) (i : Instr)
    (rest : List Instr) : Step :=
  let next (st : List Val) : Step :=
    .cont { s with frames := { f with code := rest, stack := st } :: callers }
  let fault := Step.ofFault s
  match i with
  | .unreachable => .trap "unreachable" s
  | .nop => next f.stack
  | .hole r => .hole r s
  | .block bt body => enter s f callers bt body f.stack bt.results rest rest
  | .loop bt body => enter s f callers bt body f.stack bt.params (.loop bt body :: rest) rest
  | .if_ bt thn els =>
    match popI32 f.stack with
    | some (c, st) => enter s f callers bt (if c ≠ 0 then thn else els) st bt.results rest rest
    | none => .hole "invalid:if-condition" s
  | .br d => branch s f callers d
  | .brIf d =>
    match popI32 f.stack with
    | some (c, st) => if c ≠ 0 then branch s { f with stack := st } callers d else next st
    | none => .hole "invalid:br_if-condition" s
  | .brTable ts dflt =>
    match popI32 f.stack with
    | some (c, st) => branch s { f with stack := st } callers (ts[c]?.getD dflt)
    | none => .hole "invalid:br_table-index" s
  | .return_ => ret s f callers
  | .call fi => invoke m s f callers fi f.stack rest
  | .callIndirect ti =>
    match popTableIndex f.stack with
    | none => .hole "invalid:call_indirect-index" s
    | some (slot, st) =>
      match m.table[slot]? with
      | none => .trap "undefined element" s
      | some none => .trap "uninitialized element" s
      | some (some fi) =>
        match m.funcs[fi]?, m.types[ti]? with
        | some fn, some ty =>
          if fn.type = ty then invoke m s f callers fi st rest
          else .trap "indirect call type mismatch" s
        | _, _ => .hole "invalid:call_indirect" s
  | .drop => match f.stack with | _ :: st => next st | [] => .hole "invalid:drop" s
  | .select =>
    match f.stack with
    | .i32 c :: b :: a :: st => next ((if c ≠ 0 then a else b) :: st)
    | _ => .hole "invalid:select" s
  | .localGet x =>
    match f.locals[x]? with
    | some v => next (v :: f.stack)
    | none => .hole "invalid:local-index" s
  | .localSet x =>
    match f.stack with
    | v :: st => if x < f.locals.length then
        .cont { s with frames := { f with code := rest, stack := st, locals := f.locals.set x v } :: callers }
      else .hole "invalid:local-index" s
    | [] => .hole "invalid:local.set" s
  | .localTee x =>
    match f.stack with
    | v :: _ => if x < f.locals.length then
        .cont { s with frames := { f with code := rest, locals := f.locals.set x v } :: callers }
      else .hole "invalid:local-index" s
    | [] => .hole "invalid:local.tee" s
  | .globalGet x =>
    match s.globals[x]? with
    | some v => next (v :: f.stack)
    | none => .hole "invalid:global-index" s
  | .globalSet x =>
    match f.stack with
    | v :: st => if x < s.globals.length then
        .cont { s with globals := s.globals.set x v,
                       frames := { f with code := rest, stack := st } :: callers }
      else .hole "invalid:global-index" s
    | [] => .hole "invalid:global.set" s
  | .const v => next (v :: f.stack)
  | .num op =>
    match evalNum op f.stack with
    | .ok st => next st
    | .error e => fault e
  | .load ma =>
    match popAddr m.memory64 f.stack with
    | .error e => fault e
    | .ok (a, st) =>
      let ea := a + ma.offset
      if ea < m.nullGuard then .hole "null-page-access" s
      else if !inBounds s.pages ea ma.bytes then .trap "out of bounds memory access" s
      else
        let raw := readLE s.mem ea ma.bytes
        let v := if ma.signed then Val.ofInt ma.ty (toSigned (8 * ma.bytes) raw)
                 else Val.ofTy ma.ty raw
        next (v :: st)
  | .store ma =>
    match f.stack with
    | v :: st =>
      if v.ty != ma.ty then .hole "invalid:store-type" s
      else match popAddr m.memory64 st with
        | .error e => fault e
        | .ok (a, st) =>
          let ea := a + ma.offset
          if ea < m.nullGuard then .hole "null-page-access" s
          else if !inBounds s.pages ea ma.bytes then .trap "out of bounds memory access" s
          else .cont { s with mem := writeLE s.mem ea ma.bytes v.bits,
                              frames := { f with code := rest, stack := st } :: callers }
    | [] => .hole "invalid:store" s
  | .memorySize => next (addrVal m.memory64 s.pages :: f.stack)
  | .memoryGrow =>
    match popAddr m.memory64 f.stack with
    | .error e => fault e
    | .ok (d, st) =>
      if s.pages + d ≤ m.maxPages then
        .cont { s with pages := s.pages + d,
                       frames := { f with code := rest, stack := addrVal m.memory64 s.pages :: st } :: callers }
      else next (addrVal m.memory64 (2 ^ 64 - 1) :: st)
  | .memoryCopy =>
    match popAddr m.memory64 f.stack with
    | .error e => fault e
    | .ok (n, st) => match popAddr m.memory64 st with
      | .error e => fault e
      | .ok (src, st) => match popAddr m.memory64 st with
        | .error e => fault e
        | .ok (dst, st) =>
          if n > 0 && (src < m.nullGuard || dst < m.nullGuard) then .hole "null-page-access" s
          else if !(inBounds s.pages src n && inBounds s.pages dst n) then
            .trap "out of bounds memory access" s
          else .cont { s with mem := copyBytes s.mem dst src n,
                              frames := { f with code := rest, stack := st } :: callers }
  | .memoryFill =>
    match popAddr m.memory64 f.stack with
    | .error e => fault e
    | .ok (n, st) => match popI32 st with
      | none => .hole "invalid:memory.fill" s
      | some (b, st) => match popAddr m.memory64 st with
        | .error e => fault e
        | .ok (dst, st) =>
          if n > 0 && dst < m.nullGuard then .hole "null-page-access" s
          else if !inBounds s.pages dst n then .trap "out of bounds memory access" s
          else .cont { s with mem := fillBytes s.mem dst n (b % 256),
                              frames := { f with code := rest, stack := st } :: callers }

def step (m : Module) (s : State) : Step :=
  match s.frames with
  | [] => .hole "invalid:no-frame" s
  | f :: callers =>
    match f.code with
    | i :: rest => exec m s f callers i rest
    | [] =>
      match f.labels with
      | l :: ls => .cont { s with frames := { f with code := l.after, labels := ls } :: callers }
      | [] => ret s f callers

inductive Outcome where
  | done (vals : List Val) (s : State)
  | trap (reason : String) (s : State)
  | hole (reason : String) (s : State)
  | outOfFuel (s : State)

def Outcome.exhausted : Outcome → Bool
  | .outOfFuel _ => true
  | _ => false

/-- One unit of fuel per machine step (an instruction, or leaving a block). -/
def run (m : Module) : Nat → State → Outcome
  | 0, s => .outOfFuel s
  | n + 1, s =>
    match step m s with
    | .cont s' => run m n s'
    | .finished vals s' => .done vals s'
    | .trap r s' => .trap r s'
    | .hole r s' => .hole r s'

/-- Any outcome other than exhaustion is stable when the fuel budget increases. -/
theorem run_fuel_mono (m : Module) (n k : Nat) (s : State) (o : Outcome)
    (h : run m n s = o) (hne : o.exhausted = false) : run m (n + k) s = o := by
  induction n generalizing s with
  | zero =>
    simp only [run] at h
    subst h
    simp [Outcome.exhausted] at hne
  | succ n ih =>
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e]
    simp only [run] at h ⊢
    cases hs : step m s with
    | cont s' => simp only [hs] at h ⊢; exact ih s' h
    | finished v s' => simp only [hs] at h ⊢; exact h
    | trap r s' => simp only [hs] at h ⊢; exact h
    | hole r s' => simp only [hs] at h ⊢; exact h

/-! ## Running one function -/

def instantiate (m : Module) : State :=
  let mem := m.data.foldl (fun mem seg =>
    (seg.bytes.zip (List.range seg.bytes.length)).foldl
      (fun mem (b, i) => mem.insert (seg.offset + i) b) mem) ({} : Memory)
  ⟨[], mem, m.pages, m.globals⟩

def findFunc (m : Module) (name : String) : Option Nat :=
  (m.funcs.zip (List.range m.funcs.length)).find? (fun (fn, _) => fn.name == name && fn.importName.isNone)
    |>.map (·.2)

inductive Result where
  | val (vals : List Val)
  | trap (reason : String)
  | hole (reason : String)
  | outOfFuel
  deriving Repr, Inhabited

/-- Call the defined function `name` with integer arguments, each wrapped to its
parameter's width (as a C caller's conversion would). -/
def runFunc (m : Module) (fuel : Nat) (name : String) (args : List Int) : Result :=
  match findFunc m name with
  | none => .hole s!"no-such-function:{name}"
  | some fi =>
    match m.funcs[fi]? with
    | none => .hole "invalid:function-index"
    | some fn =>
      if args.length != fn.type.params.length then .hole "arity-mismatch"
      else if fn.type.params.any (fun t => t == .f32 || t == .f64) then .hole "float-parameter"
      else
        let vals := (fn.type.params.zip args).map (fun (t, a) => Val.ofInt t a)
        let frame : Frame := ⟨fi, vals ++ fn.locals.map Val.default, fn.body, [], [],
                              fn.type.results.length⟩
        match run m fuel { instantiate m with frames := [frame] } with
        | .done vs _ => .val vs
        | .trap r _ => .trap r
        | .hole r _ => .hole r
        | .outOfFuel _ => .outOfFuel

end Autoform.Wasm
