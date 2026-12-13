# Native heap observations

The `heap-graph-v1` measurement basis records a call's input heap, outcome and final
heap. A cell is a class identity, named fields and an optional list or dictionary
payload; mutable containers and ordinary instances share one reference namespace. The
input snapshot is kept separately from live objects, so mutations cannot rewrite input
evidence. A post-state that cannot be encoded makes the observation unavailable; it does
not become a return-only observation.

```mermaid
flowchart LR
  I["input snapshot<br/>(receiver, args)"] --> C["call"]
  C --> O["outcome"]
  C --> F["final heap"]
  I --> CMP["HeapObservation.compare"]
  O --> CMP
  F --> CMP
  CMP --> V["agree / disagree /<br/>unanswered (budget)"]
```

Source: `Autoform.Core.HeapObservation.compare`.

## What `Autoform.Core.HeapObservation.compare` checks

| aspect | rule |
|---|---|
| roots | the recorded outcome and every object reachable from the input receiver or arguments |
| new objects | also those newly reachable from those objects or the return value |
| detached input objects | still checked after the call detaches them (another caller reference may retain them) |
| addresses | initial addresses fixed; fresh addresses matched injectively in both directions, preserving aliases; cycles end via a visited set |
| unreachable allocations | interpreter allocations do not affect the comparison |
| preserved | scalar kinds, floating-point bits, named object fields, container kinds, list order, dictionary insertion order |
| field lookup | by name, using the first stored binding, as Core's attribute reader does; older shadowed bindings are internal storage, not extra Python attributes |

Outside this observation: globals outside the observed roots, mutable class namespaces,
immutable-value identity, the insertion order of instance dictionaries, and Core's
internal mutation version (the separate `lawHeapPreserved` predicate compares it as part
of exact interpreter state).

## Function and class values

| case | rule |
|---|---|
| plain function value | requires a unique exported source location outside a function body or loop, no captures, defaults, annotations or custom attributes, and unchanged function state through the call |
| names / metadata | function names must be exact strings; module and documentation metadata exact strings or `None` |
| refused before metadata comparison or annotation evaluation | mutable metadata, injected mutable code constants, deferred annotation evaluators |
| refused | unresolved callables, external object storage, mutable container subclasses |
| local function | refused even without captures: separate executions can create distinct function objects sharing one code location |
| identity | two distinct observed function objects may never share one exported identity, including objects from module reexecution or `types.FunctionType` |
| code object | replacing it is a state change even if the replacement compares equal |
| class value | denotes its exact qualified declaration, not a snapshot of its class namespace |

## Budget and conformance

The checker uses structural recursion over a comparison budget. Exhaustion is an
unanswered comparison, never agreement. Generated `Obs` values carry the final graph;
`lawConform` checks it together with the return or exception. Staged proofs must
establish the complete resulting heap and outcome before checking the graph. Historical
records without this measurement basis retain their explicitly weaker return-only
meaning.

The implementation follows Python's documented distinction between object identity and
mutable contents ([data model](https://docs.python.org/3.11/reference/datamodel.html#objects-values-and-types))
and uses recursion that Lean can reduce in the kernel
([Lean reference](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/#structural-recursion)).
