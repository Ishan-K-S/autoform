# Java String model: analysis and cost (2026-10-10)

Status: **implemented (2026-10-10), batched with the other Core edits.** The analysis below is kept as written before the change; this paragraph says what was done and measured.

```mermaid
flowchart LR
  J["Java DYNAMIC_DISPATCH call<br/>outside corpus"] -->|"SourceCompiler.javaReceiver<br/>keeps receiver (arg 0)"| M["mcall"]
  M --> S["Stdlib.javaStringMethod<br/>on .str receiver"]
  S -->|"BMP string"| U["UTF-16 code-unit answer"]
  S -->|"non-BMP char"| H["none: caller's mcall: hole"]
```

## Implemented

- **Exporter:** a Java `DYNAMIC_DISPATCH` call to a method outside the corpus keeps its receiver (argument index 0) and becomes an `mcall` (`SourceCompiler.javaReceiver`). Static calls, `super.m()`, constructors and corpus methods are unchanged.
- **Core:** `Stdlib.javaStringMethod` answers `length`, `isEmpty`, `toString`, `charAt`, `substring` (1 and 2 arguments), `equals` (value), `indexOf(String)`, `indexOf(int)`, `startsWith`, `endsWith` on a `.str` receiver, with UTF-16 code-unit semantics on BMP strings. A receiver or string argument with a supplementary character answers `none` (the caller's `mcall:` hole), never a code-point answer. Java `==` on strings is still the `str:reference-equality` hole.
- **Proof and test:** 28 `java_str_*` theorems closed by `rfl` in `Stdlib.lean`, plus `javaStringMethod_nonBmp`/`_length` for all strings. `tests/test_java_strings.py` runs every theorem and a 1278-case grid on the JVM: 962 BMP cases agree, 0 disagree, 316 non-BMP cases hole (OpenJDK 17.0.15 and 21.0.7).
- **commons-lang3 re-land** (`evidence-CommonsLang3.json`):

| measure | before | after |
|---|---|---|
| compared functions | 32 | 83 |
| agreeing cases | 87 | 196 |
| inconclusive | 513 | 404 |
| divergences | 0 | 0 |
| `call:length` cases | 299 | 0 |
| `call:charAt` | 7 | 0 |
| `call:toString` | 8 | 3 |
| `str:reference-equality` | 25 | 25 |

The intermediate run's 2 divergences were a pre-existing Java `switch` lowering bug (docs/languages.md, "Java at scale"), fixed before the recorded run. The corpus was re-measured on the `jvm-signatures-statics-v5` basis in the 2026-10-21 re-land -- 125 compared / 252 agree / 348 inconclusive, `call:length` still 0 (no `length` label of any kind among the inconclusive cases). Array `.length` is a separate, static hole, `op:sizeOf:array-length`, not part of the `String` model. The current figures live in [languages.md](languages.md).

## 1. What the model must touch

| file | state before the change |
|---|---|
| `Autoform/Lang/Core/Stdlib.lean` | `builtinCore` and `knowsFree` are `none`/`false` for `.java`; `methodCore .java` answers only `java.util.List`/`Map` receivers (`add`, `get`, `size`, `isEmpty`, `contains`, `put`, `containsKey`). A `.str` receiver has no method |
| `Autoform/Lang/Core/Semantics.lean` | `evalExpr .index` indexes a `.str` only for `.javascript`; `applyBinop .java "=="` on two strings is the deliberate hole `str:reference-equality` (`stringEqIsReference`); string `+` is a `binop:+` hole |
| `cartographer/compiler/SourceCompiler.scala` (exporter, outside Core) | for a Java instance call the receiver is at argumentIndex 0 and the generic call branch keeps only `argumentIndex >= 1`, so `cs.length()` is exported as `call "length" []` and `s.charAt(i)` as `call "charAt" [i]`. The receiver is not in the AST at all (`isEmpty:boolean(CharSequence)` in `ast-CommonsLang3.json` shows it). Core would need the receiver passed as `mcall` receiver or first argument |

## 2. Can it live outside the hashed set?

`scripts/runtime_backends.py::semantics_fingerprints()` hashes every `*.lean` under `Autoform/Lang/Core` (recursively; this includes the generated `ExternalBases.lean`). Nothing else is in `semantics_sha256`. `Autoform/Lang/Imp` and `Autoform/Lang/PCode` are not hashed, and there is no `Autoform/Lang/Java` dialect layer: Java is the `.java` constructor of `Dialect` inside Core.

```mermaid
flowchart TD
  Q["add String methods<br/>outside hashed set?"] --> R1["1. Contracts"]
  Q --> R2["2. Prelude functions"]
  Q --> R3["3. Re-encode as UTF-16 list"]
  R1 -->|"assumes, does not change<br/>interpreter output"| N["fails"]
  R2 -->|"no primitive to read Val.str;<br/>no native-body hook"| N
  R3 -->|"rewrites whole Java value domain;<br/>wrong type guess = unsound"| N
  N --> A["answer: not additive;<br/>edit Core + exporter"]
```

Additive routes considered, and why each fails:

1. **Library contracts (`Autoform/Contracts.lean`, docs/contracts.md).** A `Contract` assumes a property of a hole inside a refinement proof. It does not change what the interpreter returns, and the differential oracle compares the interpreter, so a contract moves no function from inconclusive to compared. It would also turn the JVM's String behaviour into an assumption, the opposite of comparing against the JVM.
2. **Prelude functions in the generated module** (user functions win over builtins in `ctx.resolveCall`, so a function named for `String.length` would resolve). Its body needs a primitive that reads a `Val.str`. Under `.java` the only string-reading primitive is `valIn` (a substring test; `.java` shares Python's reading, while `.javascript` refuses a primitive right operand), which gives neither length, code unit, prefix nor substring. `Func` has no native-body hook, so the body is not expressible.
3. **Re-encode `String` as a list of UTF-16 code units** (lists have `size`/`get`/index under `.java`). This needs the exporter to rewrite every string literal, parameter, `+`, `==` and return value by type, the harness to encode inputs and decode results, and still has no `substring` without boxed mutation. It is a re-encoding of the whole Java value domain, not a slice, and a wrong type guess would be an unsound agreement. Not attempted.

Answer: **not additive.** The primitives must be added to `Stdlib.lean`/`Semantics.lean` (`.java` branches for `.str`: `length`, `charAt`, `substring`, `indexOf`, `startsWith`, `endsWith`, `isEmpty`, `equals`, `toString`, plus value-equality dispatch for `CharSequence`), and the exporter must keep the receiver.

## 3. Cost of the Core edit

- Every `conformance.json` records `provenance.semantics_sha256`, and `load_observations` rejects evidence whose Core hashes differ. All recorded oracle runs are therefore invalid: Cachetools, Click, Jinja2, Requests, CommonsLang3, LinuxLcm, LinuxLib/LibSample, V8Base (and every module in `Autoform/SpecsGen/*`, whose observation theorems are generated from those runs; `scripts/check_specs_fresh.py` fails until they are regenerated).
- Each needs `scripts/reland_corpus.sh` (export, render, manifest, provenance, oracle, `synth_specs.py`, ledger) and a rebuild of every module downstream of `Autoform.Lang.Core.Semantics`. Earlier re-lands took hours per large corpus (one Cachetools spec theorem module alone held 13 to 60 GB and up to 90 minutes; see `artifacts/interpreter-recovery/corpus-reland-diagnostics.json`), so the total is hours of machine time, run one build at a time under the heavy lock. This is an estimate from those re-lands, not a measurement of this change.
- The exporter change (receiver kept for Java instance calls) additionally changes `ast-CommonsLang3.json`, `ast-LangJava.json` and `ast-LangKt.json` (Kotlin rides the Java dialect); these ASTs are not byte-stable across exports (docs/languages.md, "The export is not byte-stable").

## 4. Recommended next step

Do it once, as a single Core change batched with the other Core edits that are already going to force a re-land, so the invalidation is paid once.

```mermaid
flowchart LR
  a["(a) exporter keeps receiver;<br/>one stable name per method"] --> b["(b) .java branches in<br/>Stdlib.methodCore / Semantics"]
  b --> c["(c) Lean theorems per method +<br/>JVM differential test per method"]
  c --> d["(d) one re-land of CommonsLang3,<br/>then the others"]
```

(b) uses UTF-16 code-unit semantics for BMP strings; any string containing a surrogate or non-BMP code point answers a hole (never agreeing). (c) is by computation on small domains.
