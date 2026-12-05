# Conformance

This page says how an implementation cites `jsonspec`.  It is guidance for a
consumer, not a second specification; `docs/specification.md` and the Lean
declarations define the contract.

## 1. The claim

An implementation provides an entry function

```lean
parse : Limits → Bytes → ParseResult
```

and proves

```lean
theorem conforms : Conforms parse
```

`Conforms` is an interface: it is a `Prop` over `parse`, and the proof is the
realizability witness that the implementation is the parser the contract
describes.  The specification repository ships no witness.

The contract is stated over `Bytes`, i.e. `ByteArray`.  An implementation whose
entry takes `ByteArray` uses it directly; one that takes another buffer proves a
transport to `Bytes` before citing the contract.

## 2. The three obligations

| Field | What must be proved | Typical decomposition |
| --- | --- | --- |
| `sound` | `parse l bs = .ok t` gives `t.input = bs` and a value with `TapeValue t v` | show the token list the entry builds satisfies `ValueTokens`; if the implementation has its own decoder, prove that its `some v` refines `TapeValue` |
| `rejectSound` | `parse l bs = .error (.invalid r)` denies every `ValidDocument bs v` | reuse the implementation's existing soundness theorem for syntax refusal |
| `complete` | every `ValidDocument bs v` with `Fits l bs v` is accepted with a tape spelling `v` | reuse the implementation's completeness theorem, restated with `ValidDocument` as `StrictText` and `TapeValue` for the tape |

The spec's own consequences are derived, not restated:

```lean
#check Conforms.ok_valid
#check Conforms.ok_tokenCount
#check Conforms.invalid_no_document
#check Conforms.complete_document
```

## 3. Declaration map

| Use | Specification declaration |
| --- | --- |
| logical value | `Value`, `Value.decEq` |
| accepted language | `ValidDocument`, `StrictText`, `RfcText`, `Policy` |
| grammar productions | `ValueAt`, `ArrBody`, `Elems`, `Member`, `Members`, `ObjBody`, `NumberAt`, `StringAt` |
| measures | `Value.depth`, `Value.tokenCount` |
| caller limits | `Limits`, `Limits.default`, `Fits` |
| outcomes | `ParseResult`, `ParseError`, `Reject` |
| tape | `Span`, `Punct`, `Token`, `Tape`, `ValueTokens`, `TapeValue` |
| the contract | `Conforms` |

## 4. What a consumer does not restate

- The token order and span discipline: `ValueTokens` fixes both.  An
  implementation proves its output inhabits the relation; it does not define a
  second token language.
- The value's token count: `tapeValue_length` establishes it.
- The validity of an accepted tape: `tapeValue_valid` establishes it.
- The policy on raw and escaped characters: `StrChar .strict` enforces it at
  each character, and `ValidDocument` is that reading.

## 5. Migration notes

The three implementations that currently carry their own JSON definitions can
move to this specification in stages.

### 5.1 Lean reference parser

The existing reference parser defines `ValidDocument` as
`RfcText bs v ∧ Policy v`.  This specification defines `ValidDocument` as
`StrictText bs v`.  The two presentations are intended to denote the same
language, but the equivalence is not a definitional equality and is an `S1` item
in this repository; a consumer that wants to keep the decomposed form states and
proves

```lean
(RfcText bs v ∧ Policy v) ↔ StrictText bs v
```

and rewrites through it.  A consumer that adopts `ValidDocument` directly
needs no bridge theorem for the contract itself.

The parser's existing decoder proves properties of a `decodeTape` function.
`TapeValue` is the specification-side relation, so the migration proves

```lean
decodeTape t = some v → TapeValue t v
```

for the tapes the entry produces.  This is the realizability step; it is not
assumed by `jsonspec`.

### 5.2 Verified Zig parser

The verified Zig parser is proved against the Lean reference parser's entry and
tape.  After the Lean entry is restated against `Conforms`, the lowest-cost
migration is a transitivity argument: the Zig parser's output is the reference
tape, and the reference tape satisfies `TapeValue`; no second token language is
introduced.  Where the Zig parser has its own error and refusal vocabulary, its
agreement theorem already relates the classes; `rejectSound` then follows from
the reference parser's `rejectSound` and that agreement.

### 5.3 C semantics

The C semantics repository states contracts over a C function, not over a Lean
parser.  Its binding to this specification is:

1. the C entry is related to a `Bytes → ParseResult`-shaped model (or to a
   model that produces the same tape relation), and
2. that model satisfies `Conforms`.

The specification does not depend on the C semantics; the dependency runs from
that repository to this one.

## 6. Axioms and evidence

The repository's allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`.  A consumer inherits its own axiom policy; if it imports this
specification, the imported theorems' reports are part of its evidence.  The
specification's own report is `JsonSpec/Checks.lean`, run by
`tests/checks/axioms.sh`.

A consumer's conformance theorem should be accompanied by its own
`#print axioms` report and by the exact statement of `Conforms` it closed.  A
closed `Conforms` theorem for a function that is not the shipped entry is not
evidence about the shipped entry.
