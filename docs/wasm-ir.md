# The second IR: WebAssembly

The main C path translates Joern's code property graph into the Lean Core interpreter
(`Autoform/Lang/Core`). It keeps source structure, and it refuses undefined behaviour
as named holes. The second IR translates the same C a different way: clang lowers it to
WebAssembly, and `Autoform/Lang/Wasm` gives that Wasm an executable semantics in Lean.

The two routes have only the C source in common. When both return a value for the same
call and the values differ, at least one of them is a **silent wrong answer**. That is
the failure no coverage number counts. The Wasm IR is how the source path gets checked
by a second, independent translation. It is a **cross-check, not a replacement**,
because clang gives undefined behaviour some meaning without telling you, while the Core
path refuses it.

```
            ┌─Joern─▶ CPG ─▶ neutral JSON AST ─▶ Lean Core program ─┐
C source ───┤                                                       ├─▶ compare ◀─ native cc
            └─clang wasm64 ─▶ .o ─▶ relocate ─▶ Lean Wasm module ───┘
```

## Running it

```sh
autoform wasm path/to/file.c --out Model.lean --name Model     # C -> Lean Wasm module
scripts/c_fixture_check.py --wasm-only tests/fixtures/wasm/second_ir.c   # Wasm IR vs native
scripts/c_fixture_check.py --wasm tests/fixtures/bytes/walk.c            # native vs Core vs Wasm
```

`autoform doctor` reports `clang-wasm64`. Apple's clang has no Wasm target, so on macOS
install `llvm` (`brew install llvm`). No linker is needed: relocations are applied by
`scripts/formalize_wasm.py`.

## Cross-IR verdicts (`c_fixture_check.py --wasm`)

| verdict | meaning |
|---|---|
| `agree` | Core and Wasm both return the native value |
| `CORE-SILENT-WRONG` | Core returned a value, Wasm returned the native value, and Core's value is different. **Fails the run.** |
| `wasm-covers-core-hole` | Core refused, and Wasm returned the native value |
| `core-only` | Core returned the native value, and Wasm refused (a float, an import, ...) |
| `WASM-DIFFERS` | Wasm returned a value that is not the native one: a clang or frontend issue, or UB |
| `core-refuses-ub;clang-picked-value` | a MUST-HOLE case: C leaves it undefined, and clang chose a value anyway |

A Wasm result is compared with the native value as a bit pattern at the result's width,
because Wasm types carry no signedness.

## Design

* **Target `wasm64`.** It is LP64, like the CPG export (`dataModel=lp64`), so `long`,
  `size_t` and pointers have the same widths as the native oracle. On the layout
  fixtures, clang's wasm64 `sizeof`/`offsetof` agree with the native compiler in all 11
  cases.
* **Small-step machine** with explicit frames and labels (`Autoform/Lang/Wasm/Semantics.lean`).
  `step` is not recursive, so fuel monotonicity (`run_fuel_mono`) is a short proof that
  depends only on `propext`, `Classical.choice` and `Quot.sound`.
* **Four outcomes kept apart:** `done`, `trap` (defined Wasm behaviour: out-of-bounds
  access, division by zero, `unreachable`, a bad indirect call), `hole` (not modelled),
  and `outOfFuel`.
* **C's null page is a hole.** Wasm address 0 is ordinary memory, so a null dereference
  would silently read bytes. Data is placed from `0x400`, and any access below it is the
  hole `null-page-access` (`Module.nullGuard`).
* **Imports are holes**, except `memcpy`, `memmove`, `memset` and `strlen`, which are
  modelled with C's meaning. An overlapping `memcpy` is a hole, because in C it is
  undefined behaviour.
* **Relocations.** Function, type and global indices, table slots for function pointers
  (slot 0 is NULL), and data addresses are resolved against a fixed layout. A reference to
  an `extern` object defined in another translation unit becomes the hole
  `extern-data:<name>` on the instruction that uses it, never a guessed address.

## Not modelled (holes)

Float arithmetic and float conversions (floats are carried as bit patterns, so loads,
stores, constants and reinterprets work), SIMD, threads and atomics, exceptions,
`table.*` and reference types beyond `call_indirect`, passive data segments, multiple
memories, and every import not listed above (`malloc` included). Parameters and results
of float type make the whole function a hole.

## What is trusted

* clang's C-to-Wasm lowering, which is not verified.
* `scripts/formalize_wasm.py`, the decoder and relocator. It runs outside the Lean
  kernel, as SLEIGH does for the machine-code path.
* The semantics is checked against hand-written cases by the `#guard`s in
  `Autoform/Lang/Wasm/Properties.lean`, which fail `lake build` if wrong. It has **not**
  yet been run against the official WebAssembly spec test suite. That is the next step
  before the semantics can be cited as faithful to the specification.
