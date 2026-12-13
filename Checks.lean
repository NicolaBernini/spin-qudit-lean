module

import SpinQudit

open SpinQudit
open scoped Matrix

example : encodingᴴ * encoding = 1 := encoding_isometry
example : KnillLaflamme (powerErrors 2) := knillLaflamme_linear
example : ¬ KnillLaflamme (powerErrors 3) := not_knillLaflamme_quadratic

#print axioms SpinQudit.encoding_isometry
#print axioms SpinQudit.knillLaflamme_linear
#print axioms SpinQudit.cubic_witness
#print axioms SpinQudit.not_knillLaflamme_quadratic
