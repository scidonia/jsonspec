/-
Concrete witnesses that the specification is not vacuous.

These are kernel-checked instances of the language, the tape relation, the limit
predicate, and the value measures.  They are not a parser and do not establish
`Conforms` for any function; that is the realizability obligation of each
implementation that cites the contract.
-/
import JsonSpec.Contract

namespace JsonSpec

open ByteString

/-- The bytes of `null`. -/
def nullBytes : Bytes := literal [0x6E, 0x75, 0x6C, 0x6C]

/-- `null` is a valid document. -/
theorem validDocument_null : ValidDocument nullBytes .null := by
  unfold ValidDocument StrictText TextAt
  refine ⟨0, 4, ?_, ?_, ?_⟩
  · decide
  · exact ValueAt.null (by decide)
  · decide

/-- The canonical tape for `null`: one token covering all four bytes. -/
def nullTape : Tape := ⟨nullBytes, [.null ⟨0, 4⟩]⟩

/-- The tape spells `null`. -/
theorem tapeValue_null : TapeValue nullTape .null := by
  refine ⟨4, ?_, ?_⟩
  · exact ValueTokens.null (by decide)
  · decide

/-- The token count of the value equals the tape's token count. -/
example : nullTape.tokens.length = Value.null.tokenCount := tapeValue_length tapeValue_null

/-- `null` fits the reference limits. -/
theorem fits_null : Fits Limits.default nullBytes .null := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Executable facts about the measures

`#guard` evaluates the decidable definitions; it does not decide the language
relation, which is a `Prop` over all splits of a whitespace run. -/

#guard IsSpaceB 0x20
#guard IsSpaceB 0x09
#guard IsSpaceB 0x0A
#guard IsSpaceB 0x0D
#guard !IsSpaceB 0x41
#guard decide (CharAllowed 0x41)
#guard decide (CharAllowed 0x1F600)
#guard !decide (CharAllowed 0xD800)
#guard !decide (CharAllowed 0xFDD0)
#guard Value.depth Value.null = 0
#guard Value.depth (.array []) = 1
#guard Value.depth (.array [.array []]) = 2
#guard Value.tokenCount Value.null = 1
#guard Value.tokenCount (.array []) = 2
#guard Value.tokenCount (.array [.number (literal [0x31]), .number (literal [0x32])]) = 5
#guard Value.tokenCount (.object [([0x61], .number (literal [0x31]))]) = 5

end JsonSpec
