module

public import N13.ChecksV1

/-!
# The size of the coefficients of the kernels for pairs of pairs with two common points
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- The kernels for pairs of pairs with two common points. -/
theorem wv2 : wAllT 13 weds (act tbB (mk4 0 1 0 1)) = ⟨17248639586339176440663505838183914974166612416123797746227702792775656, 18⟩ := bd_eq (by decide +kernel)

theorem ffT_val : ffT 13 13 weds tbB = ⟨46 * 17248639586339176440663505838183914974166612416123797746227702792775656, 18⟩ := (ffT_of wv1 wv2).trans (bd_eq (by decide +kernel))

end HE.FP.N13
