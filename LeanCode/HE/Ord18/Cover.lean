module

public import HE.Ord18.Data

/-!
# The order of the exponents for degree 18: no orbit is missing
-/

@[expose] public section

namespace HE.FP.Ord18

open CAP.Transport

set_option maxRecDepth 100000

theorem c0 : coverFrom 18 10 v17 0 4 = true := by decide +kernel

theorem c1 : coverFrom 18 10 v17 4 1 = true := by decide +kernel

theorem c2 : coverFrom 18 10 v17 5 1 = true := by decide +kernel

theorem c3 : coverFrom 18 10 v17 6 1 = true := by decide +kernel

theorem c4 : coverFrom 18 10 v17 7 1 = true := by decide +kernel

theorem c5 : coverFrom 18 10 v17 8 1 = true := by decide +kernel

theorem c6 : coverFrom 18 10 v17 9 4 = true := by decide +kernel

theorem c7 : coverFrom 18 10 v17 13 6 = true := by decide +kernel

end HE.FP.Ord18
