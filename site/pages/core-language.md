---
title: The Core language
group: understand
order: 2
summary: The small Lean interpreter every model runs on. Its shape is counted from the source on every build.
---
Every translated program, whatever its source language, becomes a value of one Lean type, and every property is a
theorem about its evaluation. A *dialect* carries the source language's semantics (integer width, overflow policy,
truthiness) so one interpreter covers Python, C-like languages, JavaScript, Java and Go.

{{fig 17}}

## The shape of the language

{{gen core}}

The evaluator is **fuel-indexed**: `evalExpr`, `execStmt` and `applyFunc` take a natural-number fuel, and fuel `0`
returns `outOfFuel` with the heap unchanged. A theorem about a loop is therefore a theorem about all fuels, and
non-termination is an outcome, not a hang.

## Numeric presets

A `NumConfig` selects integer width, overflow policy and shift behaviour. The presets defined in
`Autoform/Lang/Core/Numeric.lean` are:

{{gen numconfig}}

The asymmetry between `c32` (signed overflow is undefined behaviour, so it surfaces as a hole) and `c32Wrapv` (wraps)
is deliberate: a model should not pick a meaning for undefined behaviour on the code's behalf.

## Source files

Built from the repository.

| file | what it holds |
|---|---|
| {{file Autoform/Lang/Core/Syntax.lean}} | the types above: `Program`, `Func`, `Stmt`, `Expr`, `Val` |
| {{file Autoform/Lang/Core/Semantics.lean}} | `evalExpr`, `execStmt`, `applyFunc` and the heap |
| {{file Autoform/Lang/Core/Numeric.lean}} | `NumConfig` and the overflow, shift and division policies |
| {{file Autoform/Lang/Core/Stdlib.lean}} | the modelled standard library |
| {{file Autoform/Lang/Core/Float.lean}} | IEEE floating point |
| {{file Autoform/Lang/Core/ExcSafe.lean}} | exception-safety results |

For the long form see {{doc core-language.md core-language.md}}, {{doc fuel.md fuel.md}} and {{doc typed-numerics.md typed-numerics.md}}.
