# The JSON specification

This document is the normative prose of `jsonspec`.  The Lean library in
`JsonSpec/` is the machine-checked form of the same specification; a
disagreement between this page and the Lean declarations is a defect repaired in
both in one change.  This page states intent and the reading a consumer should
take; the kernel checks the definitions and the theorems.

The specification has three layers:

1. **The language.**  RFC 8259's grammar read as a relation over bytes and
   positions, restricted by RFC 7493 §2.1's character policy.
2. **The observable result.**  A tape of source-backed tokens, and the relation
   that says which token list spells which document.
3. **The contract.**  `Conforms`, the three obligations every conforming parser
   satisfies.

Nothing in the repository is a parser.  A parser is an implementation that
proves `Conforms` for its own entry function.

## 1. References

- RFC 8259, *The JavaScript Object Notation (JSON) Data Interchange Format*.
- RFC 7493, *The I-JSON Message Format*, §2.1 (character restriction) and §2.3
  (duplicate names).
- RFC 3629, *UTF-8, a transformation format of ISO 10646*, §4.

The grammar productions below name their RFC clause.  Where this page and an
RFC differ, this page defines what the contract accepts; the differences are
listed in §8.

## 2. Bytes and positions

The carrier is `Bytes`, an abbreviation for `ByteArray`
(`JsonSpec/Basic.lean`).  A position is a `Nat` index; `bs[i]?` is the byte at
`i`, `bs.size` is the length, `drop`/`take` are the list-shaped views, and `++`
is concatenation.

`skipFrom bs i` is the first index at or after `i` whose byte is not JSON
whitespace, or `bs.size` when the rest of the input is whitespace.
`skipFrom_space bs i` proves that the skipped range is exactly a `ws` run.

Whitespace is RFC 8259 §2's set: space `0x20`, tab `0x09`, line feed `0x0A`,
carriage return `0x0D`.

## 3. The logical value

`Value` (`JsonSpec/Syntax.lean`) is the logical reading:

| Constructor | Meaning |
| --- | --- |
| `null`, `bool b` | the literals |
| `string cs` | a list of Unicode code points, not a `String` |
| `number lex` | the exact source lexeme, not a numeric value |
| `array vs` | elements in source order |
| `object ms` | `(name, value)` pairs in source order |

Numbers keep their lexeme because the specification is about reading, not about
converting a numeral to a binary float.  Strings are code-point lists because
the character policy is about code points; rendering to `String` is a separate
view.  Object names may repeat: RFC 7493 §2.3's `MUST NOT` is not adopted.

## 4. The language as a reading relation

The grammar is not a BNF over strings.  A production is an inductive predicate
fixing both ends of the bytes it reads, because a parser needs to know where a
production stops.  `ValueAt m bs i v j` holds when `bs[i…j)` spells `v` in mode
`m`.

| RFC 8259 production | Declaration |
| --- | --- |
| `JSON-text = ws value ws` | `TextAt` |
| `value` | `ValueAt` |
| `array` | `ValueAt.array`, `ArrBody` |
| `object` | `ValueAt.object`, `ObjBody` |
| `member` | `Member` |
| `*( value-separator value )` | `Elems` |
| `*( value-separator member )` | `Members` |
| `number` | `NumberAt`, `RfcNumber`, `NumBody` |
| `string` | `StringAt`, `StrChars`, `StrChar` |
| `ws` | `SpaceAt`, `skipFrom` |

### 4.1 Text

`TextAt m bs v` requires a single value with whitespace before and after it:

```lean
def TextAt (m : Strictness) (bs : Bytes) (v : Value) : Prop :=
  ∃ i j, skipFrom bs 0 = i ∧ ValueAt m bs i v j ∧ skipFrom bs j = bs.size
```

Consequences of this definition, not separate checks:

- A second top-level value has no derivation.
- Trailing non-whitespace has no derivation.
- A byte-order mark has no derivation, because it is not whitespace and no
  `value` production starts with it.

### 4.2 Numbers

`RfcNumber` transcribes RFC 8259 §6:

```
number = [ minus ] int [ frac ] [ exp ]
int    = zero / ( digit1-9 *DIGIT )
frac   = decimal-point 1*DIGIT
exp    = e [ minus / plus ] 1*DIGIT
```

Leading zeros (`01`), a bare minus, a bare decimal point, an empty exponent and
a leading plus are not numbers.  `NumberAt bs i j` additionally fixes the
lexeme to `(bs.drop i).take (j - i)` and requires `i ≤ j`.

### 4.3 Strings

`StrChar m` transcribes RFC 8259 §7:

- an `unescaped` raw character, transported as UTF-8 under RFC 3629, excluding
  `"`, `\` and the control characters below `0x20`;
- the two-character escapes `\" \\ \/ \b \f \n \r \t`;
- `\uXXXX` denoting a Unicode scalar value;
- a high-surrogate escape followed by a low-surrogate escape, denoting one code
  point;
- in `.rfc` mode only, an unpaired surrogate escape, denoting its code unit.

`StrChars m` is the star over a string body and consumes the closing quote.
`StringAt m bs i j cs` holds when `bs[i] = '"'`, the body reads as `cs`, and the
closing quote is the byte at `j - 1`.

### 4.4 Containers

`Elems` and `Members` are the separated sequences.  The base case is a single
element or member, and the recursive case carries the comma and the whitespace
on both sides of it.  There is no derivation for a trailing comma, a missing
comma, or a missing colon.

## 5. The accepted language

Two modes are defined:

```lean
def RfcText (bs : Bytes) (v : Value) : Prop := TextAt .rfc bs v
def StrictText (bs : Bytes) (v : Value) : Prop := TextAt .strict bs v
```

- `RfcText` is RFC 8259 as written.  An unpaired surrogate escape has a
  derivation, duplicate object names have a derivation, and nesting depth is
  unbounded.
- `StrictText` is the same grammar with RFC 7493 §2.1's character restriction
  applied to every string character, raw or escaped, in a value or a member
  name.  A surrogate escape, a noncharacter or a code point above `U+10FFFF`
  has no strict derivation.

`ValidDocument` is the accepted language before limits:

```lean
def ValidDocument (bs : Bytes) (v : Value) : Prop := StrictText bs v
```

`Policy v` is the value-level character predicate.  `RfcText` and `Policy` are
the two ingredients a value-level presentation names; the strict reading
enforces them at each character, so `ValidDocument` selects that reading
directly.

The policy is RFC 7493 §2.1: every code point is a Unicode scalar value
(not `U+D800`–`U+DFFF`) and is not a noncharacter (`U+FDD0`–`U+FDEF`, and every
code point whose low 16 bits are `0xFFFE` or `0xFFFF`).

## 6. Measures

Two structural measures on a value make the limits statements about the input
and the value, never about a parse:

```lean
Value.depth       -- scalar 0; container 1 + deepest child; [] is 1
Value.tokenCount  -- the canonical token count; [1,2] is 5, {"a":1} is 5
```

`tokenCount` counts structural tokens, commas and delimiters included.  It is
the length of the token list `ValueTokens` produces; `tapeValue_length` proves
the equality.

## 7. The observable result

### 7.1 Result types

```lean
structure Limits where
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat

inductive Reject where ...  -- reason and position, diagnostic only
inductive ParseError where
  | invalid (reason : Reject)
  | inputTooLong
  | depthExceeded
  | outOfCapacity
inductive ParseResult where
  | ok (tape : Tape)
  | error (error : ParseError)
```

`Limits.default` is `1 MiB`, `128` levels, `1 Mi` tokens.

The outcome vocabulary is closed.  `invalid` is the only outcome that carries a
validity claim.  A limit outcome carries no syntax verdict: it says only that a
configured resource was exhausted.

### 7.2 The tape

```lean
structure Span where start stop : Nat
inductive Token where
  | punct (k : Punct) (s : Span)
  | null (s : Span)
  | bool (b : Bool) (s : Span)
  | number (s : Span)
  | string (s : Span)
structure Tape where
  input : Bytes
  tokens : List Token
```

A tape is source-backed: `input` is part of the value, and a `Span` is
meaningless beside the bytes it indexes.  No token carries a decoded payload.
A string token is a span over the literal, quotes included; a number token is a
span over the lexeme.  A consumer that wants the text or the numeral reads
`input` through the span.

`ValueTokens bs m i v j ts` is the token relation: `ts` spells `v` starting at
byte `i` and ending at byte `j`.

- A scalar is one token spanning the literal or lexeme.
- An empty container is two tokens, the opening and the closing.
- A non-empty container is the opening token, the element or member tokens,
  the separating commas, and the closing token.
- The closing token starts at `skipFrom bs <last element end>`.
- Whitespace produces no token and appears nowhere in the token list.

`ElemsTokens`, `MemberTokens` and `MembersTokens` are the body relations.
The relation is intended to be functional — a token list should determine at
most one value and end — but that theorem is a roadmap item (`S2` under
`ROADMAP.md`).  `valueTokens_sound` proves every derivation denotes a reading by
`ValueAt`.

A full tape spells a document:

```lean
def TapeValue (t : Tape) (v : Value) : Prop :=
  ∃ j, ValueTokens t.input .strict (skipFrom t.input 0) v j t.tokens ∧
       skipFrom t.input j = t.input.length
```

`tapeValue_valid` derives `ValidDocument t.input v`.  `tapeValue_length` proves
`t.tokens.length = v.tokenCount`.

The tape is a logical list.  Its physical encoding — a packed record, a span
layout, a buffer type — is not part of the language specification; a consumer
that packs it owes a refinement to this relation.

### 7.3 Fit

```lean
structure Fits (l : Limits) (bs : Bytes) (v : Value) : Prop where
  input  : bs.length ≤ l.maxInput
  depth  : v.depth ≤ l.maxDepth
  tokens : v.tokenCount ≤ l.maxTokens
```

`Fits` mentions only the input and the value.  It is the completeness premise
and never mentions a parse.

## 8. Conformance

A parser is any function `parse : Limits → Bytes → ParseResult`.  `Conforms` is
the whole of what the specification asks:

```lean
structure Conforms (parse : Limits → Bytes → ParseResult) : Prop where
  sound :
    ∀ l bs t, parse l bs = .ok t →
      t.input = bs ∧ ∃ v, TapeValue t v
  rejectSound :
    ∀ l bs r, parse l bs = .error (.invalid r) →
      ¬ ∃ v, ValidDocument bs v
  complete :
    ∀ l bs v, ValidDocument bs v → Fits l bs v →
      ∃ t, parse l bs = .ok t ∧ t.input = bs ∧ TapeValue t v
```

Read as three sentences:

1. **Nothing invalid is accepted.**  A successful parse returns the caller's
   bytes and a tape that spells a document over them.  By `tapeValue_valid`,
   that document is valid.
2. **A syntax refusal is a proof of absence.**  `invalid` is not a guess: it
   denies every document over those bytes.
3. **Every valid document within the limits is accepted.**  The premises are
   properties of the input and the value; none mentions a parse.

The public consequences are `Conforms.ok_valid`, `Conforms.ok_tokenCount`,
`Conforms.invalid_no_document` and `Conforms.complete_document`.

### 8.1 What conformance does not constrain

- **Rejection reasons.**  Which `Reject` constructor and position a refusal
  names is diagnostic.  Two conforming parsers may refuse the same input with
  different reasons, and no theorem depends on the choice.
- **Over-limit valid documents.**  `Conforms` requires accepting every valid
  document that `Fits`.  It does not require refusing a valid document that
  exceeds a limit, and it does not require accepting one.  A parser may return
  any of the three limit outcomes, or `ok`, for such an input, as long as the
  document it accepts is valid.
- **Resource use.**  No time bound, allocation bound, copying behaviour or
  packed representation is specified.
- **Numeric interpretation.**  A number is its lexeme.  Converting to a binary
  float, and the rounding that conversion performs, is outside this
  specification.
- **Rendering.**  A string is a code-point list.  Producing a `String`, a
  UTF-8 byte sequence or a display form is outside this specification.

### 8.2 Diagnosable failures

A conforming parser never returns a result a caller can mistake for success:
`ParseResult` has exactly two constructors, and a successful result carries a
tape whose relation to the input is checked by `TapeValue`.  There is no third
outcome and no packed token list that bypasses the relation.

## 9. Non-goals

- The specification does not choose a scanning algorithm, a SIMD strategy, a
  buffer layout or a parser architecture.
- It does not model an ABI, a compiled artifact or a machine state.
- It does not claim that any shipped program conforms.  That is the
  realizability obligation of each implementation, stated as `Conforms` for its
  own entry function.
- It does not adopt RFC 7493 §2.3's duplicate-name prohibition.

## 10. Evidence map

| Claim | Declaration |
| --- | --- |
| The language is RFC 8259 with positioned productions | `ValueAt`, `TextAt`, `RfcText` |
| The accepted language is the strict profile | `ValidDocument`, `StrictText`, `Policy` |
| The token relation denotes the language | `valueTokens_sound` |
| A tape spells a valid document | `tapeValue_valid` |
| The token count is the value's `tokenCount` | `tapeValue_length` |
| The contract's consequences | `Conforms.ok_valid`, `.invalid_no_document`, `.complete_document` |
| The definitions are inhabited | `validDocument_null`, `tapeValue_null`, `fits_null` |
| The admitted axioms | `JsonSpec/Checks.lean`, `tests/checks/axioms.sh` |
