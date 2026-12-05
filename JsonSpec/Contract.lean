/-
The observable parse contract.

A parser is any function from a limit configuration and a byte string to a
`ParseResult`.  `Conforms` is the whole of what the specification asks of it:

* every successful result returns the caller's bytes and a tape that spells a
  document;
* every `invalid` result is a proof that no document over those bytes exists;
* every valid document that fits the configured limits is accepted.

Nothing else is promised.  In particular the exact `Reject` constructor and its
position are diagnostics: no theorem depends on which one a refusal names, and
two conforming parsers may refuse the same input with different reasons.

A limit outcome (`inputTooLong`, `depthExceeded`, `outOfCapacity`) carries no
syntax verdict.  `Conforms` neither requires nor forbids accepting a valid
document that exceeds a limit; it requires only that a valid document within the
limits is accepted, and that no invalid document is ever accepted.
-/
import JsonSpec.Tape

namespace JsonSpec

/-- The caller's resource configuration. -/
structure Limits where
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat
deriving DecidableEq, Repr

/-- The reference configuration: 1 MiB, 128 levels, 1 Mi tokens. -/
def Limits.default : Limits :=
  { maxInput := 1048576, maxDepth := 128, maxTokens := 1048576 }

/-- Why a syntax check failed.  The constructor and its position are diagnostic;
no conformance obligation distinguishes them. -/
inductive Reject where
  | unexpectedEnd (pos : Nat)
  | unexpectedByte (pos : Nat) (found : UInt8)
  | badLiteral (pos : Nat) (lit : Bytes)
  | badNumber (pos : Nat)
  | unterminatedString (pos : Nat)
  | badEscape (pos : Nat)
  | badUTF8 (pos : Nat)
  | unpairedSurrogate (pos : Nat)
  | noncharacter (pos : Nat)
  | controlCharacter (pos : Nat)
  | expectedColon (pos : Nat)
  | expectedComma (pos : Nat)
  | expectedCloseBracket (pos : Nat)
  | expectedCloseBrace (pos : Nat)
  | trailingData (pos : Nat)
  | byteOrderMark
deriving DecidableEq, Repr

/-- The four outcomes.  `invalid` is the only one that carries a validity
claim. -/
inductive ParseError where
  | invalid (reason : Reject)
  | inputTooLong
  | depthExceeded
  | outOfCapacity
deriving DecidableEq, Repr

inductive ParseResult where
  | ok (tape : Tape)
  | error (error : ParseError)
deriving DecidableEq, Repr

/-- A valid document that fits the caller's limits.  This is the completeness
premise, and it mentions only the input and the value, never a parse. -/
structure Fits (l : Limits) (bs : Bytes) (v : Value) : Prop where
  input : bs.length ≤ l.maxInput
  depth : v.depth ≤ l.maxDepth
  tokens : v.tokenCount ≤ l.maxTokens

/-- The conformance contract. -/
structure Conforms (parse : Limits → Bytes → ParseResult) : Prop where
  /-- A successful parse returns the caller's bytes and a tape that spells a
  document over them. -/
  sound : ∀ (l : Limits) (bs : Bytes) (t : Tape),
    parse l bs = .ok t → t.input = bs ∧ ∃ v : Value, TapeValue t v
  /-- An `invalid` refusal is a proof that no document over the input exists. -/
  rejectSound : ∀ (l : Limits) (bs : Bytes) (r : Reject),
    parse l bs = .error (.invalid r) → ¬ ∃ v : Value, ValidDocument bs v
  /-- Every valid document within the limits is accepted, and its tape spells
  that document. -/
  complete : ∀ (l : Limits) (bs : Bytes) (v : Value),
    ValidDocument bs v → Fits l bs v →
      ∃ t : Tape, parse l bs = .ok t ∧ t.input = bs ∧ TapeValue t v

/-! ### The consequences a consumer reads

These restate a conjunct of `Conforms` in the form a caller uses.  They are the
public face of the contract; an implementation cites `Conforms` and derives
these rather than restating them. -/

/-- An accepted document is a valid document. -/
theorem Conforms.ok_valid {parse : Limits → Bytes → ParseResult}
    (h : Conforms parse) {l : Limits} {bs : Bytes} {t : Tape}
    (hp : parse l bs = .ok t) : ∃ v : Value, ValidDocument bs v := by
  obtain ⟨hin, v, htv⟩ := h.sound l bs t hp
  exact ⟨v, by rw [← hin]; exact tapeValue_valid htv⟩

/-- An accepted document is exactly as many tokens as its value counts. -/
theorem Conforms.ok_tokenCount {parse : Limits → Bytes → ParseResult}
    (h : Conforms parse) {l : Limits} {bs : Bytes} {t : Tape}
    (hp : parse l bs = .ok t) :
    ∃ v : Value, TapeValue t v ∧ t.tokens.length = v.tokenCount := by
  obtain ⟨_, v, htv⟩ := h.sound l bs t hp
  exact ⟨v, htv, tapeValue_length htv⟩

/-- A syntax refusal denies every document over the input. -/
theorem Conforms.invalid_no_document {parse : Limits → Bytes → ParseResult}
    (h : Conforms parse) {l : Limits} {bs : Bytes} {r : Reject}
    (hp : parse l bs = .error (.invalid r)) :
    ¬ ∃ v : Value, ValidDocument bs v :=
  h.rejectSound l bs r hp

/-- The completeness obligation in the form a caller states. -/
theorem Conforms.complete_document {parse : Limits → Bytes → ParseResult}
    (h : Conforms parse) {l : Limits} {bs : Bytes} {v : Value}
    (hv : ValidDocument bs v) (hf : Fits l bs v) :
    ∃ t : Tape, parse l bs = .ok t ∧ t.input = bs ∧ TapeValue t v :=
  h.complete l bs v hv hf

end JsonSpec
