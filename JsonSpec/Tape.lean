/-
The observable representation: what a conforming parser returns for an accepted
document.

A tape is the caller's bytes together with a list of tokens.  Every token is a
kind and a half-open byte span; no token carries a decoded payload.  The
relation `ValueTokens` says which token list spells a value over a given span of
those bytes, so a tape's meaning is read from the input through the spans.

`ValueTokens` is a relation, not a decoder function.  That is deliberate: the
specification does not pick a scanning algorithm, and an implementation proves
its own decoder refines this relation rather than the specification inheriting
the implementation's control flow.
-/
import JsonSpec.Syntax

namespace JsonSpec

open ByteString

/-- A half-open byte range into a tape's input. -/
structure Span where
  start : Nat
  stop : Nat
deriving DecidableEq, Repr

/-- The six structural tokens of RFC 8259 §2. -/
inductive Punct where
  | openBracket | closeBracket | openBrace | closeBrace | comma | colon
deriving DecidableEq, Repr

/-- The byte a structural token denotes. -/
def Punct.byte : Punct → UInt8
  | .openBracket => 0x5B
  | .closeBracket => 0x5D
  | .openBrace => 0x7B
  | .closeBrace => 0x7D
  | .comma => 0x2C
  | .colon => 0x3A

/-- A tape token: a kind and a span.  A string token is a span, not a decoded
string, and a number token is a span, not a lexeme; both are read from the input
through the span. -/
inductive Token where
  | punct (k : Punct) (s : Span)
  | null (s : Span)
  | bool (b : Bool) (s : Span)
  | number (s : Span)
  | string (s : Span)
deriving DecidableEq, Repr

/-- A tape is source-backed: the input is part of the value, so a span has no
meaning beside the bytes it indexes. -/
structure Tape where
  input : Bytes
  tokens : List Token
deriving DecidableEq, Repr

def Token.span : Token → Span
  | .punct _ s => s
  | .null s => s
  | .bool _ s => s
  | .number s => s
  | .string s => s

/-! ### The token relation

`ValueTokens bs m i v j ts` holds when, over the bytes `bs`, the token list `ts`
spells the value `v` starting at byte `i` and ending at byte `j`.  Whitespace
between tokens is not represented; each constructor fixes the span where the
grammar's `ws` runs end, using the one canonical skip function.

The relation is intended to be functional — a token list should determine at
most one value and end — but functionality is a later item; the soundness
theorem below shows every derivation denotes a reading by `ValueAt`. -/

mutual

/-- The tokens of one value. -/
inductive ValueTokens (bs : Bytes) (m : Strictness) : Nat → Value → Nat → List Token → Prop where
  /-- `null` -/
  | null {i : Nat} (h : HasPrefix bs i (literal [0x6E, 0x75, 0x6C, 0x6C])) :
      ValueTokens bs m i .null (i + 4) [.null ⟨i, i + 4⟩]
  /-- `true` -/
  | true {i : Nat} (h : HasPrefix bs i (literal [0x74, 0x72, 0x75, 0x65])) :
      ValueTokens bs m i (.bool true) (i + 4) [.bool true ⟨i, i + 4⟩]
  /-- `false` -/
  | false {i : Nat} (h : HasPrefix bs i (literal [0x66, 0x61, 0x6C, 0x73, 0x65])) :
      ValueTokens bs m i (.bool false) (i + 5) [.bool false ⟨i, i + 5⟩]
  /-- `number`: the token spans exactly one RFC 8259 §6 number lexeme. -/
  | number {i j : Nat} (h : NumberAt bs i j) :
      ValueTokens bs m i (.number ((bs.drop i).take (j - i))) j [.number ⟨i, j⟩]
  /-- `string`: the token spans the literal, quotes included. -/
  | string {i j : Nat} {cs : List Nat} (h : StringAt m bs i j cs) :
      ValueTokens bs m i (.string cs) j [.string ⟨i, j⟩]
  /-- An empty array: the opening and closing tokens, with the closing token at
  the canonical skip after the opening one. -/
  | arrayEmpty {i b : Nat} (hl : bs[i]? = some 0x5B)
      (hb : skipFrom bs (i + 1) = b) (hr : bs[b]? = some 0x5D) :
      ValueTokens bs m i (.array []) (b + 1)
        [.punct .openBracket ⟨i, i + 1⟩, .punct .closeBracket ⟨b, b + 1⟩]
  /-- A non-empty array: opening token, elements, closing token. -/
  | arrayElems {i b e : Nat} {vs : List Value} {ts : List Token}
      (hl : bs[i]? = some 0x5B) (hb : skipFrom bs (i + 1) = b)
      (he : ElemsTokens bs m b vs e ts) (hr : bs[e]? = some 0x5D) :
      ValueTokens bs m i (.array vs) (e + 1)
        (.punct .openBracket ⟨i, i + 1⟩ :: ts ++
          [.punct .closeBracket ⟨e, e + 1⟩])
  /-- An empty object. -/
  | objectEmpty {i b : Nat} (hl : bs[i]? = some 0x7B)
      (hb : skipFrom bs (i + 1) = b) (hr : bs[b]? = some 0x7D) :
      ValueTokens bs m i (.object []) (b + 1)
        [.punct .openBrace ⟨i, i + 1⟩, .punct .closeBrace ⟨b, b + 1⟩]
  /-- A non-empty object. -/
  | objectMembers {i b e : Nat} {ms : List (List Nat × Value)} {ts : List Token}
      (hl : bs[i]? = some 0x7B) (hb : skipFrom bs (i + 1) = b)
      (hm : MembersTokens bs m b ms e ts) (hr : bs[e]? = some 0x7D) :
      ValueTokens bs m i (.object ms) (e + 1)
        (.punct .openBrace ⟨i, i + 1⟩ :: ts ++
          [.punct .closeBrace ⟨e, e + 1⟩])

/-- The tokens of a non-empty element sequence, excluding the brackets.  A
trailing comma has no derivation. -/
inductive ElemsTokens (bs : Bytes) (m : Strictness) :
    Nat → List Value → Nat → List Token → Prop where
  | last {i j : Nat} {v : Value} {ts : List Token}
      (hv : ValueTokens bs m i v j ts) :
      ElemsTokens bs m i [v] (skipFrom bs j) ts
  | cons {i j e : Nat} {v : Value} {vs : List Value} {ts ts' : List Token}
      (hv : ValueTokens bs m i v j ts)
      (hc : bs[skipFrom bs j]? = some 0x2C)
      (hr : ElemsTokens bs m (skipFrom bs (skipFrom bs j + 1)) vs e ts') :
      ElemsTokens bs m i (v :: vs) e
        (ts ++ [.punct .comma ⟨skipFrom bs j, skipFrom bs j + 1⟩] ++ ts')

/-- The tokens of one member: its string token, its colon token, and its value's
tokens. -/
inductive MemberTokens (bs : Bytes) (m : Strictness) :
    Nat → (List Nat × Value) → Nat → List Token → Prop where
  | mk {i j1 j4 : Nat} {cs : List Nat} {v : Value} {ts : List Token}
      (hk : StringAt m bs i j1 cs)
      (hc : bs[skipFrom bs j1]? = some 0x3A)
      (hv : ValueTokens bs m (skipFrom bs (skipFrom bs j1 + 1)) v j4 ts) :
      MemberTokens bs m i (cs, v) j4
        ([.string ⟨i, j1⟩, .punct .colon ⟨skipFrom bs j1, skipFrom bs j1 + 1⟩] ++ ts)

/-- The tokens of a non-empty member sequence, excluding the braces.  A trailing
comma has no derivation. -/
inductive MembersTokens (bs : Bytes) (m : Strictness) :
    Nat → List (List Nat × Value) → Nat → List Token → Prop where
  | last {i j : Nat} {mem : List Nat × Value} {ts : List Token}
      (hm : MemberTokens bs m i mem j ts) :
      MembersTokens bs m i [mem] (skipFrom bs j) ts
  | cons {i j e : Nat} {mem : List Nat × Value} {ms : List (List Nat × Value)}
      {ts ts' : List Token}
      (hm : MemberTokens bs m i mem j ts)
      (hc : bs[skipFrom bs j]? = some 0x2C)
      (hr : MembersTokens bs m (skipFrom bs (skipFrom bs j + 1)) ms e ts') :
      MembersTokens bs m i (mem :: ms) e
        (ts ++ [.punct .comma ⟨skipFrom bs j, skipFrom bs j + 1⟩] ++ ts')

end

/-! ### A tape spells a document

The full-document relation: the token list spells one value, the input's leading
whitespace is skipped before it, and the input's trailing bytes are whitespace
after it.  There is no second value and no trailing non-whitespace byte. -/

def TapeValue (t : Tape) (v : Value) : Prop :=
  ∃ j : Nat,
    ValueTokens t.input .strict (skipFrom t.input 0) v j t.tokens ∧
      skipFrom t.input j = t.input.length

/-! ### Soundness

Every token derivation denotes a reading by the language relation. -/

mutual

theorem valueTokens_sound {bs : Bytes} {m : Strictness} {i : Nat} {v : Value}
    {j : Nat} {ts : List Token} (h : ValueTokens bs m i v j ts) :
    ValueAt m bs i v j := by
  cases h with
  | null h => exact ValueAt.null h
  | true h => exact ValueAt.true h
  | false h => exact ValueAt.false h
  | number h => exact ValueAt.number h
  | string h => exact ValueAt.string h
  | arrayEmpty hl hb hr =>
      refine ValueAt.array hl ?_ hr
      rw [hb]
      exact ArrBody.empty hr
  | arrayElems hl hb he hr =>
      refine ValueAt.array hl ?_ hr
      rw [hb]
      exact ArrBody.elems (elemsTokens_sound he) hr
  | objectEmpty hl hb hr =>
      refine ValueAt.object hl ?_ hr
      rw [hb]
      exact ObjBody.empty hr
  | objectMembers hl hb hm hr =>
      refine ValueAt.object hl ?_ hr
      rw [hb]
      exact ObjBody.members (membersTokens_sound hm) hr

theorem elemsTokens_sound {bs : Bytes} {m : Strictness} {i : Nat}
    {vs : List Value} {e : Nat} {ts : List Token}
    (h : ElemsTokens bs m i vs e ts) : Elems m bs i vs e := by
  cases h with
  | last hv => exact Elems.last (valueTokens_sound hv) (skipFrom_space bs _)
  | cons hv hc hr =>
      exact Elems.cons (valueTokens_sound hv) (skipFrom_space bs _) hc
        (skipFrom_space bs _) (elemsTokens_sound hr)

theorem memberTokens_sound {bs : Bytes} {m : Strictness} {i : Nat}
    {mem : List Nat × Value} {j : Nat} {ts : List Token}
    (h : MemberTokens bs m i mem j ts) : Member m bs i mem j := by
  cases h with
  | mk hk hc hv =>
      exact Member.mk hk (skipFrom_space bs _) hc (skipFrom_space bs _)
        (valueTokens_sound hv)

theorem membersTokens_sound {bs : Bytes} {m : Strictness} {i : Nat}
    {ms : List (List Nat × Value)} {e : Nat} {ts : List Token}
    (h : MembersTokens bs m i ms e ts) : Members m bs i ms e := by
  cases h with
  | last hm => exact Members.last (memberTokens_sound hm) (skipFrom_space bs _)
  | cons hm hc hr =>
      exact Members.cons (memberTokens_sound hm) (skipFrom_space bs _) hc
        (skipFrom_space bs _) (membersTokens_sound hr)

end

/-- A tape that spells `v` reads as a valid document over its input. -/
theorem tapeValue_valid {t : Tape} {v : Value} (h : TapeValue t v) :
    ValidDocument t.input v := by
  obtain ⟨j, ht, hskip⟩ := h
  unfold ValidDocument StrictText TextAt
  exact ⟨skipFrom t.input 0, j, rfl, valueTokens_sound ht, hskip⟩

/-! ### The token count

The relation's token count is the value's `tokenCount`.  This is what lets the
capacity limit be stated as a property of the value rather than of a particular
token list. -/

mutual

theorem valueTokens_length {bs : Bytes} {m : Strictness} :
    ∀ {i : Nat} {v : Value} {j : Nat} {ts : List Token},
      ValueTokens bs m i v j ts → ts.length = v.tokenCount
  | _, _, _, _, .null _ => rfl
  | _, _, _, _, .true _ => rfl
  | _, _, _, _, .false _ => rfl
  | _, _, _, _, .number _ => rfl
  | _, _, _, _, .string _ => rfl
  | _, _, _, _, .arrayEmpty _ _ _ => rfl
  | _, .array vs, _, _, .arrayElems _ _ he _ => by
      cases vs with
      | nil => cases he
      | cons v0 vs' =>
          simp only [List.length_cons, List.length_append, List.length_nil,
            Value.tokenCount]
          have h := elemsTokens_length he
          simp only [elemsCount] at h
          omega
  | _, _, _, _, .objectEmpty _ _ _ => rfl
  | _, .object ms, _, _, .objectMembers _ _ hm _ => by
      cases ms with
      | nil => cases hm
      | cons m ms' =>
          simp only [List.length_cons, List.length_append, List.length_nil,
            Value.tokenCount]
          have h := membersTokens_length hm
          simp only [membersCount] at h
          omega

theorem elemsTokens_length {bs : Bytes} {m : Strictness} :
    ∀ {i : Nat} {vs : List Value} {e : Nat} {ts : List Token},
      ElemsTokens bs m i vs e ts → elemsCount vs = ts.length + 1
  | _, _, _, _, .last hv => by
      simp only [elemsCount, valueTokens_length hv, Nat.add_zero]
  | _, _, _, _, .cons hv _ hr => by
      simp only [elemsCount, valueTokens_length hv, List.length_append,
        List.length_singleton]
      have := elemsTokens_length hr
      omega

theorem membersTokens_length {bs : Bytes} {m : Strictness} :
    ∀ {i : Nat} {ms : List (List Nat × Value)} {e : Nat} {ts : List Token},
      MembersTokens bs m i ms e ts → membersCount ms = ts.length + 1
  | _, _, _, _, .last hm => by
      simp only [membersCount, memberTokens_length hm, Nat.add_zero]
  | _, _, _, _, .cons hm _ hr => by
      simp only [membersCount, memberTokens_length hm, List.length_append,
        List.length_singleton]
      have := membersTokens_length hr
      omega

theorem memberTokens_length {bs : Bytes} {m : Strictness} :
    ∀ {i : Nat} {mem : List Nat × Value} {j : Nat} {ts : List Token},
      MemberTokens bs m i mem j ts → ts.length = mem.2.tokenCount + 2
  | _, _, _, _, .mk _ _ hv => by
      simp only [List.length_append, List.length_cons, List.length_nil,
        valueTokens_length hv]
      omega

end

/-- The tape's token count is the value's `tokenCount`. -/
theorem tapeValue_length {t : Tape} {v : Value} (h : TapeValue t v) :
    t.tokens.length = v.tokenCount := by
  obtain ⟨_, ht, _⟩ := h
  exact valueTokens_length ht

end JsonSpec
