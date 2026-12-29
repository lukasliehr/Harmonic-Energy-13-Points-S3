module

public import N13.Exact

/-!
# Thirteen points: the numbers

Rational approximations of `cos (2 π n / 13)` and `sin (2 π n / 13)`: the Taylor polynomial at a rational number near `2 π / 13`, then the
addition theorem. A program wrote the tables; the kernel checks the error bounds.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-- The Taylor polynomials. -/
theorem taylor {t : ℝ} (h : |t| ≤ 1) :
    |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)| ≤ |t| ^ 12 * (13 / (479001600 * 12)) ∧
    |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800)| ≤ |t| ^ 12 * (13 / (479001600 * 12)) := by
  have hx : ‖(t : ℂ) * Complex.I‖ = |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Complex.exp_bound (x := (t : ℂ) * Complex.I) (by rw [hx]; exact h) (n := 12) (by norm_num)
  have i5 : Complex.I ^ 5 = Complex.I := by rw [show 5 = 4 + 1 from rfl, pow_add, Complex.I_pow_four, one_mul, pow_one]
  have i6 : Complex.I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
  have i7 : Complex.I ^ 7 = -Complex.I := by rw [show 7 = 4 + 3 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_pow_three]
  have i8 : Complex.I ^ 8 = 1 := by rw [show 8 = 4 + 4 from rfl, pow_add, Complex.I_pow_four, one_mul]
  have i9 : Complex.I ^ 9 = Complex.I := by rw [show 9 = 8 + 1 from rfl, pow_add, i8, one_mul, pow_one]
  have i10 : Complex.I ^ 10 = -1 := by rw [show 10 = 8 + 2 from rfl, pow_add, i8, one_mul, Complex.I_sq]
  have i11 : Complex.I ^ 11 = -Complex.I := by rw [show 11 = 8 + 3 from rfl, pow_add, i8, one_mul, Complex.I_pow_three]
  have e : ∑ m ∈ range 12, ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
      = ((1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 : ℝ) : ℂ)
        + ((t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 : ℝ) : ℂ) * Complex.I := by
    simp only [sum_range_succ, sum_range_zero, mul_pow, i5, i6, i7, i8, i9, i10, i11, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
      Nat.factorial]
    push_cast
    ring
  rw [e, hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
  have e2 : |t| ^ 12 * (((12 : ℕ).succ : ℝ) * (((12 : ℕ).factorial : ℝ) * (12 : ℕ))⁻¹) = |t| ^ 12 * (13 / (479001600 * 12)) := by
    simp only [Nat.factorial]
    norm_num
  rw [e2] at h1
  constructor
  · have h2 := (Complex.abs_re_le_norm _).trans h1
    simpa only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero] using h2
  · have h2 := (Complex.abs_im_le_norm _).trans h1
    simpa only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add] using h2

def t13 : ℚ := 272086067385709 / 562949953421312
def cl13 : List ℤ := [1152921504606846976, 1020861293359297647, 654934062515391605, 138969330760281479, (-408831599910021189), (-862974137995822612), (-1119419701032550418), (-1119419701032550418), (-862974137995822612), (-408831599910021189), 138969330760281479, 654934062515391605, 1020861293359297647]
def sl13 : List ℤ := [0, 535789338738368237, 948835796933273905, 1144515408761697431, 1078000333348709236, 764528372877869579, 275912175746398177, (-275912175746398177), (-764528372877869579), (-1078000333348709236), (-1144515408761697431), (-948835796933273905), (-535789338738368237)]
def el13 : List ℤ := [0, 815109, 2201087, 4105719, 6450874, 9761019, 14329761, 20334238, 28441358, 39551566, 54452885, 74428570, 101625764]

def cq (n : ℕ) : ℚ := nth cl13 n / 2 ^ 60
def sq' (n : ℕ) : ℚ := nth sl13 n / 2 ^ 60
def eq' (n : ℕ) : ℚ := nth el13 n / 2 ^ 60

theorem θ13_near : |θ13 - t13| ≤ 1 / 2 ^ 50 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold θ13 t13
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem start13 : |C13 1 - cq 1| ≤ eq' 1 ∧ |S13 1 - sq' 1| ≤ eq' 1 := by
  have h0 : 0 ≤ t13 ∧ t13 ≤ 1 ∧
      |(1 - t13 ^ 2 / 2 + t13 ^ 4 / 24 - t13 ^ 6 / 720 + t13 ^ 8 / 40320 - t13 ^ 10 / 3628800) - cq 1|
        + t13 ^ 12 * (13 / (479001600 * 12)) + 1 / 2 ^ 50 ≤ eq' 1 ∧
      |(t13 - t13 ^ 3 / 6 + t13 ^ 5 / 120 - t13 ^ 7 / 5040 + t13 ^ 9 / 362880 - t13 ^ 11 / 39916800) - sq' 1|
        + t13 ^ 12 * (13 / (479001600 * 12)) + 1 / 2 ^ 50 ≤ eq' 1 := by decide +kernel
  obtain ⟨a0, a1, a2, a3⟩ := h0
  have a0' : (0 : ℝ) ≤ (t13 : ℚ) := by exact_mod_cast a0
  have a1' : ((t13 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast a1
  have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have a3' := (Rat.cast_le (K := ℝ)).2 a3
  push_cast at a2' a3'
  obtain ⟨h1, h2⟩ := taylor (t := (t13 : ℚ)) (by rw [abs_of_nonneg a0']; exact a1')
  rw [abs_of_nonneg a0'] at h1 h2
  have h3 := (Real.abs_cos_sub_cos_le θ13 t13).trans θ13_near
  have h4 := (Real.abs_sin_sub_sin_le θ13 t13).trans θ13_near
  have e1 : C13 1 = Real.cos θ13 := by unfold C13; rw [Nat.cast_one, one_mul]
  have e2 : S13 1 = Real.sin θ13 := by unfold S13; rw [Nat.cast_one, one_mul]
  rw [e1, e2]
  constructor
  · refine le_trans ?_ a2'
    refine (abs_sub_le _ (Real.cos (t13 : ℚ)) _).trans ?_
    have := abs_sub_le (Real.cos (t13 : ℚ)) _ _ |>.trans (add_le_add_left h1 |((1 - (t13 : ℚ) ^ 2 / 2 + (t13 : ℚ) ^ 4 / 24 - (t13 : ℚ) ^ 6 / 720 + (t13 : ℚ) ^ 8 / 40320 - (t13 : ℚ) ^ 10 / 3628800) - (cq 1 : ℚ) : ℝ)|)
    linarith
  · refine le_trans ?_ a3'
    refine (abs_sub_le _ (Real.sin (t13 : ℚ)) _).trans ?_
    have := abs_sub_le (Real.sin (t13 : ℚ)) _ _ |>.trans (add_le_add_left h2 |(((t13 : ℚ) - (t13 : ℚ) ^ 3 / 6 + (t13 : ℚ) ^ 5 / 120 - (t13 : ℚ) ^ 7 / 5040 + (t13 : ℚ) ^ 9 / 362880 - (t13 : ℚ) ^ 11 / 39916800) - (sq' 1 : ℚ) : ℝ)|)
    linarith

theorem step13_ok : allBelow (fun k => decide (0 ≤ eq' k ∧
    eq' k * (|cq 1| + |sq' 1| + 2 * eq' 1) + (|cq k| + |sq' k|) * eq' 1 + |cq k * cq 1 - sq' k * sq' 1 - cq (k + 1)| ≤ eq' (k + 1) ∧
    eq' k * (|cq 1| + |sq' 1| + 2 * eq' 1) + (|cq k| + |sq' k|) * eq' 1 + |sq' k * cq 1 + cq k * sq' 1 - sq' (k + 1)| ≤ eq' (k + 1))) 12
    = true := by decide +kernel

theorem mul_near {x y a b e e1 : ℝ} (h1 : |x - a| ≤ e) (h2 : |y - b| ≤ e1) : |x * y - a * b| ≤ e * (|b| + e1) + |a| * e1 := by
  have h3 : |y| ≤ |b| + e1 := by
    have := abs_sub_abs_le_abs_sub y b
    linarith
  have e0 : x * y - a * b = (x - a) * y + a * (y - b) := by ring
  rw [e0]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

theorem near13 : ∀ k < 13, |C13 k - cq k| ≤ eq' k ∧ |S13 k - sq' k| ≤ eq' k
  | 0, _ => by
      have h : (1 : ℚ) = cq 0 ∧ 0 = sq' 0 ∧ 0 = eq' 0 := by decide +kernel
      rw [C13_zero, S13_zero, ← h.1, ← h.2.1, ← h.2.2]
      norm_num
  | k + 1, hk => by
      obtain ⟨h1, h2⟩ := near13 k (by omega)
      obtain ⟨h3, h4⟩ := start13
      have h5 := allBelow_of step13_ok (show k < 12 by omega)
      simp only [decide_eq_true_eq] at h5
      obtain ⟨-, a1, a2⟩ := h5
      have a1' := (Rat.cast_le (K := ℝ)).2 a1
      have a2' := (Rat.cast_le (K := ℝ)).2 a2
      push_cast at a1' a2'
      constructor
      · refine le_trans ?_ a1'
        rw [C13_add]
        have b1 := mul_near h1 h3
        have b2 := mul_near h2 h4
        have e0 : C13 k * C13 1 - S13 k * S13 1 - (cq (k + 1) : ℚ) = (C13 k * C13 1 - (cq k : ℚ) * (cq 1 : ℚ)) - (S13 k * S13 1 - (sq' k : ℚ) * (sq' 1 : ℚ))
          + ((cq k : ℚ) * (cq 1 : ℚ) - (sq' k : ℚ) * (sq' 1 : ℚ) - (cq (k + 1) : ℚ)) := by ring
        rw [e0]
        refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))) _)
        ring
      · refine le_trans ?_ a2'
        rw [S13_add]
        have b1 := mul_near h2 h3
        have b2 := mul_near h1 h4
        have e0 : S13 k * C13 1 + C13 k * S13 1 - (sq' (k + 1) : ℚ) = (S13 k * C13 1 - (sq' k : ℚ) * (cq 1 : ℚ)) + (C13 k * S13 1 - (cq k : ℚ) * (sq' 1 : ℚ))
          + ((sq' k : ℚ) * (cq 1 : ℚ) + (cq k : ℚ) * (sq' 1 : ℚ) - (sq' (k + 1) : ℚ)) := by ring
        rw [e0]
        refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))) _)
        ring

end HE
