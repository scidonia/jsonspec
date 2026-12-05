# jsonspec

A canonical, implementation-neutral specification of JSON: RFC 8259's grammar
read as a relation over bytes and positions, restricted by RFC 7493 §2.1's
character policy, together with the observable parse contract every conforming
implementation satisfies.

There is no parser in this repository.  An implementation imports the
specification and proves `Conforms` for its own entry function.  The
specification is the definition; an implementation is a witness.

## What is specified

- **The language.**  `ValueAt` / `TextAt` fix both ends of every production.
  `ValidDocument` is the strict reading: RFC 8259 with RFC 7493 §2.1's
  character restriction applied at each string character.
  `RfcText` is the unconstrained grammar; `Policy` is the value-level
  character predicate.
- **The tape.**  `Tape` is the caller's bytes and a list of source-backed
  tokens.  `ValueTokens` says which token list spells which value over which
  byte range; `TapeValue` says a full tape spells a document.
  `valueTokens_sound` / `tapeValue_valid` connect the relation to the language.
- **The limits.**  `Limits`, `Fits`: input length, container depth and token
  count are stated over the input and the value, never over a parse.
- **The outcomes.**  `ParseResult` is `ok` with a tape, or `error` with an
  `invalid` reason or one of three limit outcomes.  `invalid` is the only
  outcome that carries a validity claim.
- **The contract.**  `Conforms parse` is soundness, rejection soundness and
  completeness.  `docs/specification.md` states each obligation and what it
  does not constrain.

## Build

```bash
lake build
bash tests/checks/axioms.sh
```

Lean `4.35.0`, selected by `lean-toolchain`.  There are no Lake dependencies.

`tests/checks/axioms.sh` compiles the witnesses and the `#print axioms` report
in `JsonSpec/Checks.lean`, and requires every report to name only `propext`,
`Classical.choice` and `Quot.sound`.  `sorryAx` is not allowed.

## Layout

| Path | Contents |
| --- | --- |
| `JsonSpec/ByteString.lean` | the `ByteArray` byte interface |
| `JsonSpec/Bytes.lean` | whitespace, digits, hex, UTF-8 helpers, `skipFrom`, character policy |
| `JsonSpec/Utf8.lean` | RFC 3629's `UTF8-char` relation |
| `JsonSpec/Syntax.lean` | `Value`, the RFC 8259 reading relation, `ValidDocument` |
| `JsonSpec/Tape.lean` | spans, tokens, the token relation, tape soundness |
| `JsonSpec/Contract.lean` | limits, outcomes, `Fits`, `Conforms` |
| `JsonSpec/Examples.lean` | concrete witnesses and executable measure facts |
| `JsonSpec/Checks.lean` | the axiom report |
| `docs/specification.md` | the normative prose |
| `docs/conformance.md` | how an implementation cites the contract |
| `ROADMAP.md` | landed items, next items, and known limits |

## Citing the contract

```lean
import JsonSpec

open JsonSpec

theorem myParser_conforms : Conforms myParse := ...
```

`docs/conformance.md` lists the three obligations, the declaration map, and the
migration path for an implementation that already carries its own JSON
definitions.

## Status and limits

The specification is complete for the language, the tape relation, the limit
vocabulary and the conformance contract.  It deliberately does not contain:

- a parser, a scanner, a decoder function or a reference executable;
- a numeric interpretation (a number is its source lexeme);
- a rendering of strings to `String` or UTF-8;
- a packed tape layout or an ABI;
- a proof that any shipped program conforms.

Those are implementation and consumer obligations.  `ROADMAP.md` records the
remaining specification-side items, including the equivalence between the
strict reading and the decomposed `RfcText ∧ Policy` presentation.

## License

Apache License 2.0.  See [LICENSE](LICENSE) and [NOTICE](NOTICE).
