# Numeric semantics through Joern

`cartographer/export_ast.sc` preserves the source language and promoted integer type in Core operator names: `num:java:i64:+`, `num:go:u64:<<`, `num:c:u32:<`, and `num:js:i32:>>>`, for example. The existing neutral AST, renderer, and interpreter remain the pipeline; no additional source parser is used. `Autoform/Lang/Core/TypedNumeric.lean` interprets these operators using the existing `NumConfig`, `IntType`, and kernel-reducible floating-point model. Untagged operators in older AST artifacts retain their previous dialect semantics; regenerate an AST with Joern to obtain the new type information.

```mermaid
flowchart LR
  S["source<br/>Java / Go / C / JS"] --> J["Joern CPG"]
  J --> E["export_ast.sc:<br/>promote types, sequence effects"]
  E --> A["neutral AST:<br/>num:lang:type:op"]
  A --> I["TypedNumeric.lean<br/>NumConfig / IntType / float model"]
  I --> R["value, or ub:* / numeric:unknown-type hole"]
  D["AUTOFORM_DATA_MODEL<br/>--param dataModel"] --> E
```

## Exporter rules

| area | rule |
|---|---|
| C promotions | derived from operand types when Joern reports the result as `ANY` |
| Java | byte/short/char promote to int; long operands preserved |
| Go | declared integer width preserved; integer constants converted to the other operand's type |
| assignment | integer assignments, compound assignments and increments convert the result to the known destination type |
| C `?:` | arithmetic conditional converts the selected branch to the common type before an enclosing operation consumes it |
| unresolved | scalar arithmetic produces `numeric:unknown-type:<op>` rather than assuming int32 |
| C literals | use magnitude, radix, suffix, and target model: Joern can report an out-of-range literal as `int` |
| `f(void)` | Joern's unnamed `void` parameter is removed, so the function takes no arguments |
| casts | explicit integer casts use the source language's type rules, including Java's byte and char widths |
| operator names | Joern's `<operator>` and `<operators>` spellings normalized at the exporter boundary, including compound bitwise and remainder assignments |

**Effect sequencing**

- Lifted condition effects run at each loop test and on the appropriate `continue` paths.
- Logical `&&` and `||` keep right-hand effects on the selected branch.
- Binary operands are saved before later lifted effects can overwrite their values; the same applies to ordinary call arguments and indexed reads.
- Compound assignments in Python, Java and JavaScript save the old value before lifted right-hand effects; field updates also retain the original receiver.
- C/C++ aggregate boxing is restricted to those languages so it cannot discard Python object construction or alias assignments.

**Local C structs.** For a C struct defined inside a function, Joern can omit its member declarations. The exporter recovers complete, plain integer fields from that local's CPG source span and keys them by the declaring variable. This supports field-width conversion without sharing a tag's definition across functions. Nested aggregates, bitfields, attributes, pointer fields and ambiguous declarations are not recovered this way.

## Interpreter semantics

The tagged interpreter covers integer arithmetic, comparisons, bitwise operators, and shifts.

| language | behavior |
|---|---|
| Java | masks shift counts; wraps overflow |
| Go | wraps overflow, including minimum-integer division by -1; permits shift counts larger than the word width |
| C | signed overflow and invalid shifts produce `ub:*` holes; negative signed right shifts retain the existing arithmetic-shift target assumption |
| JS | bitwise ops coerce Number values to 32 bits, including binary64 rounding, truncation, NaN, and infinity; `>>>` returns an unsigned result. String/object coercion remains a hole. BigInt not implemented; ordinary JS Number arithmetic beyond the safe-integer range not fixed |

Java and JS right-shift tokens are checked against the CPG child source text because Joern can use either right-shift operator name for both `>>` and `>>>`. Grouping parentheses are accepted only when both complete child expressions match the surrounding source; a nested shift token cannot determine its parent's operator.

## Data model and limits

`AUTOFORM_DATA_MODEL=lp64` is the source CLI default. Set it to `llp64` or `ilp32` for the appropriate target, or `unknown` to refuse target-sized types. The same choice is available directly as `--param dataModel=...` to the Joern exporter. Fixed-width integer types are independent of this setting. This parameter does not claim to describe every ABI, C integer representation, enum layout, or compiler flag.

Still needing separate semantic work: function-boundary conversions, assignments with unresolved destination types, floating-point promotion, general callee/receiver and assignment evaluation order, unsequenced C effects, user-defined operators, and other languages. The Go fixtures cover constant arithmetic and shifts whose width comes from the return context; unresolved constant or contextual types remain holes. Parsing a language with Joern is not proof of its coverage.

Generated conformance proofs stage execution before comparing observations. They use kernel reduction with a proof-producing `cbv` fallback for expensive bitwise reductions; no native-evaluation axiom is introduced. The axiom audit and independent kernel replay check this on the emitted modules.

## Commands

Kernel boundary/refusal checks:

```sh
python3 -m pytest tests/test_source_numeric.py::test_typed_numeric_kernel -q
```

Source → CPG → JSON → Lean comparisons against CPython, Java, Go, C, and Node:

```sh
AUTOFORM_TEST_JOERN=1 python3 -m pytest tests/test_source_numeric.py -q
```

The test requires Joern, Lean, `java`/`javac`, `go`, `cc`, and `node`. `JOERN_HOME` accepts the install root or its `joern-cli` directory. It builds current semantics before comparing and checks a representative translated claim by kernel reduction. These fixtures establish numeric behavior for the tested operations, not whole language or whole-codebase equivalence.

## Sequence indexing and unverified JS cases

The native corpus also retains strict expected-failure tests for JavaScript array construction and string indexing. Those cases remain unverified and are excluded from agreement counts. JavaScript arrays require reference identity and aliasing; string indexing requires UTF-16 semantics.

- Python list indexing has a separate regression for replacing the container while evaluating the index.
- Python list and tuple indices are adjusted relative to their length when negative, then checked against both bounds before conversion to a natural number. Out-of-range indices raise `IndexError`; very large negative integers cannot clamp to element zero.
- The sequence-boundary kernel test derives its expected outcomes from CPython and runs without Joern.

Language rules: [Java numeric operators](https://docs.oracle.com/javase/specs/jls/se25/html/jls-15.html#jls-15.17), [C conditional and assignment conversions](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [C++ integer literal types](https://eel.is/c++draft/lex.icon), [Go integer operators](https://go.dev/ref/spec#Integer_operators), and [ECMAScript ToInt32](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-toint32).

## The differential suite, run across every language

`tests/test_source_numeric.py::test_joern_native_numeric` is parameterised over the language matrix and gated behind `AUTOFORM_TEST_JOERN=1`, so it does not run in an ordinary `pytest` invocation — it parses with Joern, exports, renders, and compares against the real runtime for each language. Run in full (Joern 4.0.606, `cc`, `node`, `javac`, `go`):

    5 passed, 2 xfailed

**No open numeric divergence.** Every arithmetic, shift, bitwise, short-circuit, assignment-order and call-order case in the matrix agrees with its native runtime. That is a measurement, not an absence of reports: "no known divergence" and "the suite was run and says so" are different claims, and only the second one is evidence.

The two `xfail`s were `strict`, so they would fail the suite if they started passing -- and both marks have now been REMOVED, because the implementation landed. What each one needed, for the record:

* **`indexSnapshot`** — JavaScript array literals need reference and identity semantics. This is now *closer* than the reason recorded against it. The JS frontend lowers `[a, b]` to `__ecma.Array.factory()` followed by `.push(a)`, `.push(b)`, which is exactly the mutable-container idiom `docs/boxed-containers.md` now implements — a boxed `Obj` with a `.list` payload, mutated in place. Three things remain, and none is aliasing:
  1. `__ecma.Array.factory()` must translate to an empty boxed array;
  2. the boxing gate in `evalExpr` must admit `.javascript` as well as `.python` (JS arrays are reference types, so this is correct rather than convenient);
  3. `push` needs JavaScript semantics — it returns the new **length**, where Python's `append` returns `None`, so `Stdlib.method` cannot simply be routed there for `.javascript`.
* **`indexString`** — UTF-16 string indexing, which is a separate representation question and unrelated to containers.
