module

public import N13.Base
public import N13.ChecksV2
public import N13.F3

/-!
# The size of the value of the polynomial in three variables
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

theorem f3_small : crtOk F3.natAbs 1 (2 ^ (250 * 361)) (ffT 13 13 weds tbB) KsF = true := crtOk_of ffT_val (by decide +kernel)

end HE.FP.N13
