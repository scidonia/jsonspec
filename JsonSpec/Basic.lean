/-
The byte carrier and the kind of every byte the language mentions.

This module fixes the vocabulary the rest of the specification is written
against: a packed byte vector, RFC 8259 §2's whitespace set, §6's digits and hex
digits, RFC 3629's UTF-8 character relation, and RFC 7493 §2.1's character
policy.  It defines no JSON value, grammar production, token or limit.
-/
import JsonSpec.ByteString
import JsonSpec.Bytes
import JsonSpec.Utf8
