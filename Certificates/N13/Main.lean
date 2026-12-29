module

public import N13.Endgame
public import N13.Bound

/-!
# Thirteen points: the theorem
-/

@[expose] public section

namespace HE

/-- **The minimal harmonic energy of thirteen points on the three-sphere.** -/
theorem harmonic13 : Harmonic13 := harmonic13_of (B := FP.N13.B) (by decide +kernel) FP.N13.penaltyBound

end HE
