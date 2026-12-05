# Roadmap

The scope is the language, the tape relation, the limits and the conformance
contract.  A parser, a scanner, a packed layout, an ABI, numeric conversion and
rendering are consumer obligations.

## Landed

- **S0 — byte and character base.**  `JsonSpec/ByteString.lean`,
  `JsonSpec/Bytes.lean`, `JsonSpec/Utf8.lean`: the `ByteArray` interface, the
  whitespace/digit/hex primitives, `skipFrom` with its whitespace lemmas, the
  RFC 3629 character relation, and the RFC 7493 §2.1 policy.
- **S0 — the language.**  `JsonSpec/Syntax.lean`: `Value`, the RFC 8259
  productions as `ValueAt` and its body relations, `RfcText`, `StrictText`,
  `Policy`, `ValidDocument`, `Value.depth`, `Value.tokenCount`.
- **S0 — the tape relation.**  `JsonSpec/Tape.lean`: `Span`, `Token`, `Tape`,
  `ValueTokens`, `ElemsTokens`, `MemberTokens`, `MembersTokens`, `TapeValue`,
  `valueTokens_sound`, `tapeValue_valid`, `tapeValue_length`.
- **S0 — the contract.**  `JsonSpec/Contract.lean`: `Limits`, `Reject`,
  `ParseError`, `ParseResult`, `Fits`, `Conforms`, and the public consequences.
- **S0 — witnesses.**  `JsonSpec/Examples.lean`: `null` is a valid document,
  its canonical tape spells it, it fits the reference limits, and the measures
  evaluate as stated.
- **S0 — checks.**  `JsonSpec/Checks.lean` and `tests/checks/axioms.sh`: the
  advertised theorems have an axiom report, and the report names only the
  allowed set.

## Next

- **S1 — the decomposed presentation.**  Prove
  `ValidDocument bs v ↔ RfcText bs v ∧ Policy v`, so a consumer that already
  states the accepted language as the unconstrained grammar plus the
  value-level policy can rewrite to the strict reading, and back.
- **S2 — determinism.**  Prove that a token list determines at most one value
  and end under `ValueTokens`, and that a tape spells at most one document.
  The relation is intended to be functional; the theorem is not yet stated.
- **S3 — span discipline.**  Prove that `TapeValue` implies the span facts a
  consumer reads without a separate check: spans are ordered, non-empty, inside
  the input, and every punctuation span is one byte.
- **S4 — decoder refinement.**  Provide the interface a consumer uses when it
  has a `decode : Tape → Option Value` function: `decode t = some v` exactly
  when `TapeValue t v`, with the specification side stated relationally and the
  consumer's decoder as the realizability item.
- **S5 — packed tape contract (optional).**  If consumers share a packed
  encoding, state the refinement from the packed buffer to `Tape` as a named
  interface.  The logical tape is the contract; the encoding is not.
- **S6 — consumer migration.**
  - The Lean reference parser: restate its entry against `Conforms`, prove
    `decodeTape t = some v → TapeValue t v`, and use the S1 equivalence if it
    keeps `RfcText ∧ Policy`.
  - The verified Zig parser: make the reference tape's `TapeValue` the shared
    object, so agreement with the reference entry composes into `Conforms`.
  - The C semantics: relate its C entry to a model satisfying `Conforms`, as
    described in `docs/conformance.md`.
- **S7 — executability (optional).**  A `#guard`-driven accepted/refused
  corpus would exercise the definitions on concrete bytes.  The language
  relation is a `Prop` with a quantified whitespace range, so this needs a
  decidable reference view; it is not required by the contract.

## Known limits of the current state

- `Conforms` is an interface with no realizability witness in this repository.
  Each implementation owns that proof.
- The exact `Reject` constructor and position are unconstrained.
- A valid document that exceeds a limit may be accepted or refused; only
  within-limit acceptance is required.
- Numbers are source lexemes; no binary conversion is specified.
- Strings are code-point lists; no rendering is specified.
- The equivalence between the strict reading and the decomposed
  `RfcText ∧ Policy` presentation is an S1 item, not a definitional equality.
- `ValueTokens` functionality and span discipline are S2/S3 items; the
  soundness and token-count theorems are landed.
