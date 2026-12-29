module

public import N13.ChecksV

/-!
# The size of the coefficients of the kernels for pairs of pairs with one common point
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- The kernels for pairs of pairs with one common point. -/
theorem wv1 : wAllT 13 weds (act tbB (mk4 0 1 0 2)) = ⟨17248639586339176440663505838183914974166612416123797746227702792775656, 18⟩ := bd_eq (by decide +kernel)

end HE.FP.N13
