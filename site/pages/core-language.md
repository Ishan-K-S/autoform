---
title: The Core language
group: understand
order: 2
summary: The small Lean interpreter that every model runs on. The figures on this page are read from the source at build time.
---
Every translated program, whatever its source language, becomes a value of one Lean type, and every property is a
theorem about how that value evaluates. A *dialect* records the parts of the semantics that depend on the source
language, such as integer width, overflow and truthiness, so one interpreter handles Python, C-like languages,
JavaScript, Java and Go.

{{fig 17}}

## The shape of the language

{{gen core}}

The evaluator is **fuel-indexed**: `evalExpr`, `execStmt` and `applyFunc` take a natural number called fuel, and at
fuel `0` they return `outOfFuel` and leave the heap unchanged. A theorem about a loop therefore has to hold for every
amount of fuel, and a program that does not terminate returns `outOfFuel` instead of running forever.

## Numeric presets

A `NumConfig` selects integer width, overflow policy and shift behaviour. The presets defined in
`Autoform/Lang/Core/Numeric.lean` are:

{{gen numconfig}}

`c32` and `c32Wrapv` differ on purpose. In `c32`, signed overflow is undefined behaviour and becomes a hole; in
`c32Wrapv` it wraps. The model does not choose a meaning for undefined behaviour that the code itself does not
specify.

## Source files

This table is generated from the repository.

| file | what it holds |
|---|---|
| {{file Autoform/Lang/Core/Syntax.lean}} | the types above: `Program`, `Func`, `Stmt`, `Expr`, `Val` |
| {{file Autoform/Lang/Core/Semantics.lean}} | `evalExpr`, `execStmt`, `applyFunc` and the heap |
| {{file Autoform/Lang/Core/Numeric.lean}} | `NumConfig` and the overflow, shift and division policies |
| {{file Autoform/Lang/Core/Stdlib.lean}} | the modelled standard library |
| {{file Autoform/Lang/Core/Float.lean}} | IEEE floating point |
| {{file Autoform/Lang/Core/ExcSafe.lean}} | exception-safety results |

For the long form see {{doc core-language.md core-language.md}}, {{doc fuel.md fuel.md}} and {{doc typed-numerics.md typed-numerics.md}}.
