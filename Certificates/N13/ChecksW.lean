module

public import N13.Base
public import N13.ChecksV
public import N13.W3

/-!
# The size of the value of the wedge blocks
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

theorem copr_ok : copr Ks = true := by decide +kernel

theorem coprF_ok : copr KsF = true := by decide +kernel

theorem w3_small : crtOk W3.natAbs 3 (2 ^ (250 * 676)) (wAllT 13 weds tbB) Ks = true := crtOk_of wv0 (by decide +kernel)

end HE.FP.N13
