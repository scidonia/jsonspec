import JsonSpec.Basic
import JsonSpec.Syntax
import JsonSpec.Tape
import JsonSpec.Contract
import JsonSpec.Examples

/-!
# The JSON specification

A self-contained, implementation-neutral specification of the JSON language and
of the observable parse contract any conforming implementation satisfies.

The language is RFC 8259's grammar read as a relation over bytes and positions,
restricted by RFC 7493 §2.1's character policy.  The contract names the result
type, the tape representation, the limit vocabulary, and the soundness,
rejection-soundness and completeness obligations.  Nothing here contains a
parser.
-/
