module

import ProphetSeparation.SignCert
import ProphetSeparation.SignCert.Replay

/-!
# Axiom reports for the depletion sign certificate

Run `lake env lean scripts/CheckSignCert.lean` for this subset of `Verify.lean`.
The full audit also requires the certificate check itself to be axiom-free.
-/

#print axioms ProphetSeparation.SignCert.Sign
#print axioms ProphetSeparation.SignCert.Checker.check_sound
#print axioms ProphetSeparation.SignCert.Checker.sign_of_check
#print axioms ProphetSeparation.SignCert.Checker.certificate_ok
#print axioms ProphetSeparation.SignCert.sign
