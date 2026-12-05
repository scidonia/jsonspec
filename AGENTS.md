# Repository instructions

`jsonspec` is the canonical JSON specification.  It defines the language, the
observable tape relation and the parse contract.  It contains no parser.

Pins: Lean `4.35.0` (`lean-toolchain`).  There are no Lake dependencies.

## Build and checks

- Build: `lake build`.
- Axiom and witness checks: `bash tests/checks/axioms.sh`.  It compiles
  `JsonSpec/Checks.lean`, runs the `#guard` facts in `JsonSpec/Examples.lean`,
  and requires every `#print axioms` report to name only the allowed set.
- `LAKE=/path/to/lake` may be set when the pinned `lake` is not on `PATH`.

## Allowed axioms

Every theorem may depend only on `propext`, `Classical.choice` and
`Quot.sound`.  `sorryAx` is not allowed.  Any further axiom must be recorded
here before it is used, and every advertised theorem gets `#print axioms`
evidence in `JsonSpec/Checks.lean`.

## Normative prose

`docs/specification.md` is the normative prose.  The Lean declarations are the
machine-checked form of the same specification.  A change to the language, the
tape relation, the limits or the contract updates the page and the Lean module
together; the prose states intent and the kernel checks the statement.  A
disagreement between them is a defect, not a precedence question.

`README.md` and `docs/conformance.md` describe the repository and how a
consumer cites it; they are not independent sources of the specification.

## Contracts

`JsonSpec/Tape.lean`, `JsonSpec/Contract.lean`, `JsonSpec/Examples.lean`,
`JsonSpec/Checks.lean`, `docs/specification.md` and
`tests/checks/axioms.sh` are contracts.  An implementation does not edit one to
make a check pass.

## Scope

This repository defines what a conforming JSON parser accepts and returns.  It
does not define a parser, a scanning algorithm, a packed tape layout, an ABI, a
numeric conversion, a string rendering, or a performance property.  A change
that adds one of those belongs in a consumer, or is a scope decision recorded
in `ROADMAP.md` first.

A conformance theorem for a shipped entry is the consumer's obligation.  The
specification's `Conforms` is an interface and ships no realizability witness.

## Repository vocabulary

Source, comments, documentation, commit messages and branch names describe the
repository's subject.  They do not name a planning process, a workflow role, an
agent or a model, and commits carry no agent attribution.
