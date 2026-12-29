module

public import HE.FourPointStepsSound
public import HE.Ord18.Cover
public import HE.Ord18.P1
public import HE.Ord18.P2
public import HE.Ord18.P3
public import HE.Ord18.P4
public import HE.Ord18.P5

/-!
# The order of the exponents for degree 18
-/

@[expose] public section

namespace HE.FP.Ord18

set_option maxRecDepth 100000

/-- All lines. -/
def L : List Ln := (((((((((((((((L1 ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7) ++ L8) ++ L9) ++ L10) ++ L11) ++ L12) ++ L13) ++ L14) ++ L15) ++ L16) ++ L17

theorem part : Part 40 T W 10 18 L 0 0 0 0 u17 T v17 41659165095 := (((((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append p10).append p11).append p12).append p13).append p14).append p15).append p16).append p17

theorem cover_ok : cover 18 10 v17 = true := cover_of fun a ha => by
  have h : (0 ≤ a ∧ a < 4) ∨ (4 ≤ a ∧ a < 5) ∨ (5 ≤ a ∧ a < 6) ∨ (6 ≤ a ∧ a < 7) ∨ (7 ≤ a ∧ a < 8) ∨ (8 ≤ a ∧ a < 9) ∨ (9 ≤ a ∧ a < 13) ∨ (13 ≤ a ∧ a < 19) := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact coverFrom_spec c0 a (by omega) (by omega)
  · exact coverFrom_spec c1 a (by omega) (by omega)
  · exact coverFrom_spec c2 a (by omega) (by omega)
  · exact coverFrom_spec c3 a (by omega) (by omega)
  · exact coverFrom_spec c4 a (by omega) (by omega)
  · exact coverFrom_spec c5 a (by omega) (by omega)
  · exact coverFrom_spec c6 a (by omega) (by omega)
  · exact coverFrom_spec c7 a (by omega) (by omega)

/-- The list passes the test. -/
theorem ok : orderOk 18 10 40 e L 41659165095 = true :=
  orderOk_of (M := 676) part (by decide) (by decide) (by decide +kernel) (by decide) cover_ok

end HE.FP.Ord18
