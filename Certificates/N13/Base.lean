module

public import N13.Certificate
public import HE.FourPointModMain

/-!
# The wedge blocks and the moduli
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000

/-- The moduli are `2 ^ K - 1` for these `K`. -/
def Ks : List Nat := [37500, 37499, 37493, 37489, 37487, 37483, 37481, 37469, 37463, 37459, 37453, 37451, 37447, 37441, 37439, 37423, 37421, 37409, 37403, 37399, 37397, 37393, 37391, 37379, 37369, 37363, 37361, 37357, 37351, 37343, 37339, 37337, 37327, 37321, 37313, 37309, 37307, 37277, 37273, 37267, 37253, 37249, 37243, 37241, 37231, 37229, 37223, 37217, 37211, 37201, 37199, 37189, 37181, 37171, 37159, 37157, 37153, 37151, 37139, 37133, 37127, 37123, 37117, 37097, 37087, 37073, 37067, 37061, 37057, 37049, 37039, 37021, 37019, 37013, 37003, 36997, 36979, 36977, 36973, 36947, 36943, 36931, 36929]

/-- The moduli for the polynomial in three variables. -/
def KsF : List Nat := [37500, 37499, 37493, 37489, 37487, 37483, 37481, 37469, 37463, 37459, 37453, 37451, 37447, 37441, 37439, 37423, 37421, 37409, 37403, 37399, 37397, 37393, 37391, 37379, 37369, 37363, 37361, 37357, 37351, 37343, 37339, 37337, 37327, 37321, 37313, 37309, 37307, 37277, 37273, 37267, 37253, 37249, 37243, 37241]

/-- The terms of the wedge blocks are correct. -/
theorem weds_ok : ∀ B ∈ weds, B.ok = true := by
  intro B hB
  simp only [weds, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem weds_M : ∀ B ∈ weds, B.n + 2 * B.m ≤ 13 := by decide +kernel

end HE.FP.N13
