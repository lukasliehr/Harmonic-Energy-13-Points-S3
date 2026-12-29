module

public import N13.Near

/-!
# Thirteen points: the theorem from the four-point bound

`harmonic13_of`: the lower bound `B + 2⁻¹⁸ ∑_{i<j} ∏_v (t_ij - v)² ≤ E` with `208 / 5 ≤ B + ω / 2¹⁸` implies `Harmonic13`.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

theorem mod13_near (n : ℕ) : |C13 n - cq (n % 13)| ≤ eq' (n % 13) ∧ |S13 n - sq' (n % 13)| ≤ eq' (n % 13) := by
  have h := near13 (n % 13) (Nat.mod_lt _ (by norm_num))
  rw [(congr13 (Nat.mod_mod n 13)).1, (congr13 (Nat.mod_mod n 13)).2] at h
  exact h

theorem T13_near {c : ℕ} (hc : c < 3) : |T13 c - (vs13.getD c 0 : ℚ)| ≤ num13.η := by
  have h : allBelow (fun c => decide ((eq' (rep13 c % 13) + eq' ((5 * rep13 c) % 13)) / 2 +
      |(cq (rep13 c % 13) + cq ((5 * rep13 c) % 13)) / 2 - vs13.getD c 0| ≤ num13.η)) 3 = true := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true (allBelow_of h hc))
  push_cast at h1
  refine le_trans ?_ h1
  have h2 := (mod13_near (rep13 c)).1
  have h3 := (mod13_near (5 * rep13 c)).1
  have e : T13 c - (vs13.getD c 0 : ℚ) = ((C13 (rep13 c) - cq (rep13 c % 13)) / 2 + (C13 (5 * rep13 c) - cq ((5 * rep13 c) % 13)) / 2)
      + (((cq (rep13 c % 13) : ℚ) + (cq ((5 * rep13 c) % 13) : ℚ)) / 2 - (vs13.getD c 0 : ℚ)) := by
    unfold T13 f13
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
  rw [abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

theorem T13_lt {c : ℕ} (hc : c < 3) : T13 c < 1 := by
  have h : allBelow (fun c => decide (vs13.getD c 0 + num13.η < 1)) 3 = true := by decide +kernel
  have h1 := (Rat.cast_lt (K := ℝ)).2 (of_decide_eq_true (allBelow_of h hc))
  push_cast at h1
  have := (abs_le.1 (T13_near hc)).2
  linarith

theorem energy13 : energy X13 = 208 / 5 := by
  have h := energy_orbit (m := 3) (c := fun i j : Fin 13 => modelCol P13 i j) (fun i j hij => (gram13 hij).1)
    (n := fun _ => 4) (T := T13) onSphere13 (fun i j hij => (gram13 hij).2) count13
  rw [Fin.sum_univ_three] at h
  change 2 * energy X13 = ((13 : ℕ) : ℝ) * (((4 : ℚ) : ℝ) * (1 / (2 * (1 - T13 0))) + ((4 : ℚ) : ℝ) * (1 / (2 * (1 - T13 1)))
    + ((4 : ℚ) : ℝ) * (1 / (2 * (1 - T13 2)))) at h
  have a0 : 1 - T13 0 ≠ 0 := by linarith [T13_lt (c := 0) (by norm_num)]
  have a1 : 1 - T13 1 ≠ 0 := by linarith [T13_lt (c := 1) (by norm_num)]
  have a2 : 1 - T13 2 ≠ 0 := by linarith [T13_lt (c := 2) (by norm_num)]
  have p : (1 - T13 0) * (1 - T13 1) * (1 - T13 2) = 65 / 64 := by linear_combination -e1_13 + e2_13 - e3_13
  have q : (1 - T13 1) * (1 - T13 2) + (1 - T13 0) * (1 - T13 2) + (1 - T13 0) * (1 - T13 1) = 13 / 4 := by
    linear_combination -2 * e1_13 + e2_13
  have r : 1 / (2 * (1 - T13 0)) + 1 / (2 * (1 - T13 1)) + 1 / (2 * (1 - T13 2)) = 8 / 5 := by
    have : 1 / (2 * (1 - T13 0)) + 1 / (2 * (1 - T13 1)) + 1 / (2 * (1 - T13 2))
        = ((1 - T13 1) * (1 - T13 2) + (1 - T13 0) * (1 - T13 2) + (1 - T13 0) * (1 - T13 1)) / (2 * ((1 - T13 0) * (1 - T13 1) * (1 - T13 2))) := by
      field_simp
    rw [this, p, q]
    norm_num
  push_cast at h
  linarith

theorem colours13 : ∀ c12 < P13.V.length, ∃ l, checkAll P13 0 c12 l = true := fun c12 h => by
  have h' : c12 < 3 := h
  interval_cases c12
  · exact ⟨_, check13_0_0⟩
  · exact ⟨_, check13_0_1⟩
  · exact ⟨_, check13_0_2⟩

/-- `1 / √2` -/
def h13 : ℚ := 70710678118654752 / 10 ^ 17

theorem h13_near : |1 / √2 - h13| ≤ 1 / 10 ^ 16 := by
  have hr2 : √2 ≤ 1.41421356237309505 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hr2' : 1.41421356237309504 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have e : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero, one_mul]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  rw [e]
  unfold h13
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The approximation of `x13 n k`. -/
def xq (n k : ℕ) : ℚ := match k with | 0 => cq (n % 13) | 1 => sq' (n % 13) | 2 => cq ((5 * n) % 13) | _ => sq' ((5 * n) % 13)
def xe (n k : ℕ) : ℚ := match k with | 0 => eq' (n % 13) | 1 => eq' (n % 13) | 2 => eq' ((5 * n) % 13) | _ => eq' ((5 * n) % 13)

theorem x13_near (n : ℕ) (k : Fin 4) : |x13 n k - xq n k| ≤ xe n k := by
  fin_cases k
  · exact (mod13_near n).1
  · exact (mod13_near n).2
  · exact (mod13_near (5 * n)).1
  · exact (mod13_near (5 * n)).2

theorem near13_ok : allBelow (fun i => allBelow (fun k => decide (
    num13.σ * (1 / 10 ^ 16 * (|xq i k| + xe i k) + |h13| * xe i k) + |num13.σ * (h13 * xq i k) - ent D13F.X i k| ≤ 1 ∧
    num13.σ * 4 / 13 * (1 / 10 ^ 16 * (|xq i k| + xe i k) + |h13| * xe i k) + |num13.σ * 4 / 13 * (h13 * xq i k) - ent D13F.Xh i k| ≤ 1))
    4) 13 = true := by decide +kernel

theorem X13_near (i : Fin 13) (k : Fin 4) {s : ℚ} (hs : 0 ≤ s) {n : ℤ}
    (h : s * (1 / 10 ^ 16 * (|xq i k| + xe i k) + |h13| * xe i k) + |s * (h13 * xq i k) - n| ≤ 1) : |(s : ℝ) * X13 i k - n| ≤ 1 := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  push_cast at h1
  refine le_trans ?_ h1
  have h2 := mul_near h13_near (x13_near i k)
  rw [X13_eq]
  have e : (s : ℝ) * (1 / √2 * x13 i k) - n = s * (1 / √2 * x13 i k - (h13 : ℚ) * (xq i k : ℚ)) + (s * ((h13 : ℚ) * (xq i k : ℚ)) - n) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_nonneg hs']
  exact mul_le_mul_of_nonneg_left h2 hs'

theorem om13_ok : omOk D13F vs13 (fun _ => 4) num13.η (num13.σ ^ 2 * num13.βs / 2) num13.eO = true := by decide +kernel

noncomputable def mX13 : Matrix (Fin 13) (Fin 4) ℝ := X13

/-- **Thirteen points**: the theorem from the lower bound with the penalty. -/
theorem harmonic13_of {B : ℚ} (hB : 208 / 5 ≤ B + 1 / 2 ^ 18 * om13) (h : PenaltyBound 13 B (1 / 2 ^ 18) vs13) : Harmonic13 := by
  refine ⟨?_, energy13⟩
  have hlt : ∀ {i j : Fin 13}, i ≠ j → ∑ k, X13 i k * X13 j k < 1 := fun {i j} hij => by
    rw [(gram13 hij).2]
    exact T13_lt (gram13 hij).1
  have hinj : Function.Injective X13 := fun i j e => by
    by_contra hij
    have g1 := hlt hij
    have g2 : ∑ k, X13 i k * X13 j k = 1 := by
      rw [← e, ← onSphere13 i]
      exact sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have hσ : (0 : ℚ) ≤ num13.σ := by decide +kernel
  refine unique_of (N := 13) (P := P13) (D := D13F) (Q := Q13) (rows := rows13) (cols := cols13) (γ := gam13) (cs := cells13)
    (a := 0) (a' := 0) (n := num13) rfl rfl (by norm_num) (by decide) rfl cells13_ok cheb13_ok colours13 colours13 (by norm_num) form13_ok
    psd13_ok num13_ok mX13 ((4 / 13 : ℝ) • mX13) ((13 / 4 : ℝ) • 1) (OmO (fun i j => modelCol P13 i j) (fun _ => 4) T13 3)
    onSphere13 hinj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i j hij
    change |∑ k, X13 i k * X13 j k - _| ≤ _
    rw [(gram13 hij).2]
    exact T13_near (gram13 hij).1
  · intro i j hij
    change _ = 1 / (2 * (1 - ∑ k, X13 i k * X13 j k) ^ 2)
    rw [(gram13 hij).2]
    unfold OmO
    rw [if_neg hij]
    rfl
  · exact OmO_mul (L := fun a _ => T13 a) (fun i j hij => (gram13 hij).1) (fun i k a => class13 i k a) (fun k => by simp)
  · ext k l
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_apply, mul_apply, smul_eq_mul]
    have e : ∑ j, mX13ᵀ k j * mX13 j l = if k = l then 13 / 4 else 0 := dual13 k l
    rw [e]
    by_cases hkl : k = l
    · rw [if_pos hkl, hkl, Matrix.one_apply_eq]; norm_num
    · rw [if_neg hkl, Matrix.one_apply_ne hkl, mul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  · intro i k
    have g1 := allBelow_of near13_ok i.2
    have g := of_decide_eq_true (allBelow_of g1 k.2)
    exact X13_near i k hσ g.1
  · intro i k
    have g1 := allBelow_of near13_ok i.2
    have g := of_decide_eq_true (allBelow_of g1 k.2)
    have := X13_near i k (s := num13.σ * 4 / 13) (by positivity) g.2
    have e : (num13.σ : ℝ) * ((4 / 13 : ℝ) • mX13) i k = ((num13.σ * 4 / 13 : ℚ) : ℝ) * X13 i k := by
      rw [Matrix.smul_apply, smul_eq_mul]
      unfold mX13
      push_cast
      ring
    rw [e]
    exact this
  · intro i j
    have := omOk_sound (P := P13) (T := T13) om13_ok (fun i j hij => (gram13 hij).1) (fun a ha => T13_near ha) i j
    push_cast at this
    exact this
  · change energy X13 ≤ _
    rw [energy13]
    have := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at this ⊢
    exact this

end HE
