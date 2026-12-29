module

public import N13.Base
public import N13.ChecksV2
public import N13.F3

/-!
# The polynomial in three variables: its value and its size
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

theorem L3_val : isInt (p3S L3 250 1 19 361) false f3N = true := by decide +kernel

theorem L3_bd : (Nat.ble (ffB 13 13 weds L3).d 18 && Nat.blt (ffB 13 13 weds L3).n (2 ^ 250)) = true := ffB_of ffT_val (by decide +kernel)

end HE.FP.N13
