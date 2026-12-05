/-
The axiom report.  Every theorem the specification advertises is printed here,
and `tests/checks/axioms.sh` requires each report to name only the allowed set.
-/
import JsonSpec.Examples

#print axioms JsonSpec.valueTokens_sound
#print axioms JsonSpec.elemsTokens_sound
#print axioms JsonSpec.membersTokens_sound
#print axioms JsonSpec.tapeValue_valid
#print axioms JsonSpec.valueTokens_length
#print axioms JsonSpec.tapeValue_length
#print axioms JsonSpec.Conforms.ok_valid
#print axioms JsonSpec.Conforms.ok_tokenCount
#print axioms JsonSpec.Conforms.invalid_no_document
#print axioms JsonSpec.Conforms.complete_document
#print axioms JsonSpec.validDocument_null
#print axioms JsonSpec.tapeValue_null
#print axioms JsonSpec.fits_null
