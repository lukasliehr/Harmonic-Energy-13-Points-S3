module

public import HE.Final

/-!
# Configurations with one orbit

For 12 and 13 points every point has the same number `n c` of neighbours of the colour `c`, and the sum of these neighbours is a
multiple of the point (coordinate by coordinate). The matrix `Ω`, the criticality, the energy and the approximations of `Ω` follow
from the values `T c` of the inner products.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-- A number between two numbers that are close to `n`. -/
theorem close_between {x l h a n e : ℝ} (h1 : l ≤ x) (h2 : x ≤ h) (h3 : |a * l - n| ≤ e) (h4 : |a * h - n| ≤ e) : |a * x - n| ≤ e := by
  obtain ⟨p1, p2⟩ := abs_le.1 h3
  obtain ⟨q1, q2⟩ := abs_le.1 h4
  rcases le_total 0 a with h | h
  · have k1 := mul_le_mul_of_nonneg_left h1 h
    have k2 := mul_le_mul_of_nonneg_left h2 h
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have k1 := mul_le_mul_of_nonpos_left h1 h
    have k2 := mul_le_mul_of_nonpos_left h2 h
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `1 / (2 (1 - t)²)` -/
noncomputable def gO (t : ℝ) : ℝ := 1 / (2 * (1 - t) ^ 2)

/-- The same for rational numbers, and the error if `t` is known up to `η`. -/
def gQ (v : ℚ) : ℚ := 1 / (2 * (1 - v) ^ 2)
def gE (v η : ℚ) : ℚ := gQ (v + η) - gQ v

theorem gQ_cast (v : ℚ) : ((gQ v : ℚ) : ℝ) = gO v := by
  unfold gQ gO
  push_cast
  rfl

theorem gO_near {t : ℝ} {v η : ℚ} (h : |t - v| ≤ η) (h1 : 0 < 1 - v - η) (h2 : gQ v - gQ (v - η) ≤ gE v η) :
    |gO t - gQ v| ≤ gE v η := by
  obtain ⟨p1, p2⟩ := abs_le.1 h
  have h1' : (0 : ℝ) < 1 - v - η := by exact_mod_cast h1
  have k1 : gO t ≤ gO ((v + η : ℚ) : ℝ) := by
    unfold gO
    refine one_div_le_one_div_of_le (by push_cast; nlinarith [sq_pos_of_pos h1']) ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by push_cast; linarith) (by push_cast; linarith) 2) (by norm_num)
  have k2 : gO ((v - η : ℚ) : ℝ) ≤ gO t := by
    unfold gO
    refine one_div_le_one_div_of_le (by nlinarith [sq_pos_of_pos (show (0 : ℝ) < 1 - t by linarith)]) ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 2) (by norm_num)
  rw [← gQ_cast] at k1 k2
  have h2' : ((gQ v : ℚ) : ℝ) - (gQ (v - η) : ℚ) ≤ (gE v η : ℚ) := by exact_mod_cast h2
  have e : ((gE v η : ℚ) : ℝ) = (gQ (v + η) : ℚ) - (gQ v : ℚ) := by unfold gE; push_cast; rfl
  exact abs_le.2 ⟨by linarith, by linarith⟩

section

variable {N m : ℕ}

/-- The matrix `Ω` for the colours `c`, the numbers of neighbours `n` and the values `T`. -/
noncomputable def OmO (c : Fin N → Fin N → ℕ) (n : ℕ → ℚ) (T : ℕ → ℝ) (m : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  if i = j then -∑ a : Fin m, (n a : ℝ) * (gO (T a) * T a) else gO (T (c i j))

/-- A sum over the neighbours, colour by colour. -/
theorem sum_colours {c : Fin N → Fin N → ℕ} (hc : ∀ i j, i ≠ j → c i j < m) (i : Fin N) (f : ℕ → ℝ) (x : Fin N → ℝ) :
    ∑ j, (if i = j then 0 else f (c i j) * x j) = ∑ a : Fin m, f a * ∑ j with i ≠ j ∧ c i j = a, x j := by
  have h1 : ∀ j, (if i = j then 0 else f (c i j) * x j) = ∑ a : Fin m, if i ≠ j ∧ c i j = a then f a * x j else 0 := by
    intro j
    by_cases h : i = j
    · rw [if_pos h]
      exact (sum_eq_zero fun a _ => if_neg fun e => e.1 h).symm
    · rw [if_neg h, sum_eq_single ⟨c i j, hc i j h⟩ (fun a _ ha => if_neg fun e => ha (Fin.ext e.2.symm))
        (fun e => absurd (mem_univ _) e), if_pos ⟨h, rfl⟩]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_filter]

/-- **The criticality.** -/
theorem OmO_mul {c : Fin N → Fin N → ℕ} (hc : ∀ i j, i ≠ j → c i j < m) {n : ℕ → ℚ} {T : ℕ → ℝ} {X : Matrix (Fin N) (Fin 4) ℝ}
    {L : ℕ → Fin 4 → ℝ} (h1 : ∀ i k, ∀ a : Fin m, ∑ j with i ≠ j ∧ c i j = a, X j k = n a * L a k * X i k)
    (h2 : ∀ k, ∑ a : Fin m, (n a : ℝ) * (gO (T a) * (L a k - T a)) = 0) : OmO c n T m * X = 0 := by
  ext i k
  rw [mul_apply, Matrix.zero_apply]
  have e1 : ∀ j, OmO c n T m i j * X j k = (if i = j then (-∑ a : Fin m, (n a : ℝ) * (gO (T a) * T a)) * X j k else 0)
      + if i = j then 0 else gO (T (c i j)) * X j k := fun j => by
    unfold OmO
    by_cases h : i = j
    · rw [if_pos h, if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, if_neg h, zero_add]
  simp only [e1]
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ i), sum_colours hc i (fun a => gO (T a)) (fun j => X j k)]
  simp only [h1]
  have e2 : (-∑ a : Fin m, (n a : ℝ) * (gO (T a) * T a)) * X i k + ∑ a : Fin m, gO (T a) * (n a * L a k * X i k)
      = (∑ a : Fin m, (n a : ℝ) * (gO (T a) * (L a k - T a))) * X i k := by
    rw [neg_mul, sum_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e2, h2, zero_mul]

/-- **The energy.** -/
theorem energy_orbit {c : Fin N → Fin N → ℕ} (hc : ∀ i j, i ≠ j → c i j < m) {n : ℕ → ℚ} {T : ℕ → ℝ} {X : Fin N → Fin 4 → ℝ}
    (hX : OnSphere X) (hg : ∀ i j, i ≠ j → ∑ k, X i k * X j k = T (c i j))
    (h1 : ∀ i, ∀ a : Fin m, ((univ.filter fun j => i ≠ j ∧ c i j = a).card : ℚ) = n a) :
    2 * energy X = N * ∑ a : Fin m, (n a : ℝ) * (1 / (2 * (1 - T a))) := by
  rw [Local.energy_eq X hX]
  have k1 := Local.sum_pairs (fun i j => if i = j then 0 else 1 / (2 * (1 - ∑ k, X i k * X j k))) (fun i j => by
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), ip_symm]) (fun i => if_pos rfl)
  have k2 : ∑ i, ∑ j with i < j, (if i = j then 0 else 1 / (2 * (1 - ∑ k, X i k * X j k)))
      = ∑ i, ∑ j with i < j, 1 / (2 * (1 - ∑ k, X i k * X j k)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => if_neg (mem_filter.1 hj).2.ne
  rw [← k2, ← k1]
  have k3 : ∀ i : Fin N, ∑ j, (if i = j then 0 else 1 / (2 * (1 - ∑ k, X i k * X j k)))
      = ∑ a : Fin m, (n a : ℝ) * (1 / (2 * (1 - T a))) := by
    intro i
    have e : ∀ j, (if i = j then 0 else 1 / (2 * (1 - ∑ k, X i k * X j k)))
        = if i = j then 0 else 1 / (2 * (1 - T (c i j))) * (fun _ => (1 : ℝ)) j := fun j => by
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, hg i j h, mul_one]
    simp only [e]
    rw [sum_colours hc i (fun a => 1 / (2 * (1 - T a))) (fun _ => 1)]
    refine sum_congr rfl fun a _ => ?_
    have h2 : ((univ.filter fun j => i ≠ j ∧ c i j = a).card : ℝ) = n a := by exact_mod_cast h1 i a
    rw [sum_const, nsmul_eq_mul, mul_one, h2, mul_comm]
  simp only [k3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end

/-! ## The approximations of `Ω` -/

/-- `∑_{a < m} f a` -/
def sumQ' (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | a + 1 => sumQ' f a + f a

theorem sumQ'_cast (f : ℕ → ℚ) : ∀ m : ℕ, ((sumQ' f m : ℚ) : ℝ) = ∑ a : Fin m, ((f a : ℚ) : ℝ)
  | 0 => by simp [sumQ']
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    unfold sumQ'
    rw [Rat.cast_add, sumQ'_cast f m]
    rfl

/-- The test for the approximations of `Ω`. -/
def omOk (D : Data) (vs : List ℚ) (n : ℕ → ℚ) (η s e : ℚ) : Bool :=
  decide (0 ≤ s) && allBelow (fun a => decide (0 < 1 - vs.getD a 0 - η ∧ gQ (vs.getD a 0) - gQ (vs.getD a 0 - η) ≤ gE (vs.getD a 0) η ∧
    0 ≤ n a ∧ |vs.getD a 0| + η ≤ 1 ∧ s * gE (vs.getD a 0) η + |s * gQ (vs.getD a 0) - (nth D.om a : ℚ)| ≤ e)) vs.length &&
  allBelow (fun i => decide (|s * (-sumQ' (fun a => n a * (gQ (vs.getD a 0) * vs.getD a 0)) vs.length) - (nth D.omd i : ℚ)|
    + s * sumQ' (fun a => n a * (gE (vs.getD a 0) η + gQ (vs.getD a 0) * η)) vs.length ≤ e)) D.N

theorem omOk_sound {D : Data} {P : Par} {vs : List ℚ} {n : ℕ → ℚ} {η s e : ℚ} {T : ℕ → ℝ} (h : omOk D vs n η s e = true)
    (hc : ∀ i j : Fin D.N, i ≠ j → modelCol P i j < vs.length) (hT : ∀ a < vs.length, |T a - (vs.getD a 0 : ℚ)| ≤ η) (i j : Fin D.N) :
    |(s : ℝ) * OmO (fun i j => modelCol P i j) n T vs.length i j - ((omE D P i j : ℤ) : ℝ)| ≤ e := by
  simp only [omOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have h0' : (0 : ℝ) ≤ s := by exact_mod_cast h0
  have k : ∀ a < vs.length, |gO (T a) - (gQ (vs.getD a 0) : ℚ)| ≤ (gE (vs.getD a 0) η : ℚ) := fun a ha => by
    have := allBelow_of h1 ha
    simp only [decide_eq_true_eq] at this
    exact gO_near (hT a ha) this.1 this.2.1
  unfold OmO omE
  rw [beq_fin]
  by_cases hij : i = j
  · rw [if_pos hij, decide_eq_true hij]
    have h3 := allBelow_of h2 i.2
    simp only [decide_eq_true_eq] at h3
    have h4 := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at h4
    rw [sumQ'_cast, sumQ'_cast] at h4
    have h5 : |∑ a : Fin vs.length, (n a : ℝ) * (gO (T a) * T a)
        - ∑ a : Fin vs.length, ((n a * (gQ (vs.getD a 0) * vs.getD a 0) : ℚ) : ℝ)|
        ≤ ∑ a : Fin vs.length, ((n a * (gE (vs.getD a 0) η + gQ (vs.getD a 0) * η) : ℚ) : ℝ) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      have m0 := allBelow_of h1 a.2
      simp only [decide_eq_true_eq] at m0
      obtain ⟨-, -, m1, m2, -⟩ := m0
      have m1' : (0 : ℝ) ≤ n a := by exact_mod_cast m1
      have m2' : |((vs.getD a 0 : ℚ) : ℝ)| + η ≤ 1 := by exact_mod_cast m2
      have m3 := k a a.2
      have m4 := hT a a.2
      have m5 : |T a| ≤ 1 := by
        have : T a = (T a - (vs.getD a 0 : ℚ)) + (vs.getD a 0 : ℚ) := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by linarith)
      have m6 : (0 : ℝ) ≤ (gQ (vs.getD a 0) : ℚ) := by rw [gQ_cast]; unfold gO; positivity
      push_cast
      have e : (n a : ℝ) * (gO (T a) * T a) - n a * ((gQ (vs.getD a 0) : ℚ) * (vs.getD a 0 : ℚ))
          = n a * ((gO (T a) - (gQ (vs.getD a 0) : ℚ)) * T a + (gQ (vs.getD a 0) : ℚ) * (T a - (vs.getD a 0 : ℚ))) := by ring
      rw [e, abs_mul, abs_of_nonneg m1']
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) m1'
      · rw [abs_mul]
        refine (mul_le_mul m3 m5 (abs_nonneg _) ((abs_nonneg _).trans m3)).trans (le_of_eq (mul_one _))
      · rw [abs_mul, abs_of_nonneg m6]
        exact mul_le_mul_of_nonneg_left m4 m6
    set A := ∑ a : Fin vs.length, (n a : ℝ) * (gO (T a) * T a)
    set A' := ∑ a : Fin vs.length, ((n a * (gQ (vs.getD a 0) * vs.getD a 0) : ℚ) : ℝ)
    set E := ∑ a : Fin vs.length, ((n a * (gE (vs.getD a 0) η + gQ (vs.getD a 0) * η) : ℚ) : ℝ)
    have e : (s : ℝ) * -A - ((nth D.omd i : ℤ) : ℝ) = (s * -A' - ((nth D.omd i : ℤ) : ℝ)) + s * (-(A - A')) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) h4)
    rw [abs_mul, abs_of_nonneg h0', abs_neg]
    exact mul_le_mul_of_nonneg_left h5 h0'
  · rw [if_neg hij, decide_eq_false hij]
    have ha := hc i j hij
    have h3 := allBelow_of h1 ha
    simp only [decide_eq_true_eq] at h3
    have h4 := (Rat.cast_le (K := ℝ)).2 h3.2.2.2.2
    push_cast at h4
    have e : (s : ℝ) * gO (T (modelCol P i j)) - ((nth D.om (modelCol P i j) : ℤ) : ℝ)
        = s * (gO (T (modelCol P i j)) - (gQ (vs.getD (modelCol P i j) 0) : ℚ))
          + (s * (gQ (vs.getD (modelCol P i j) 0) : ℚ) - ((nth D.om (modelCol P i j) : ℤ) : ℝ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add_left ?_ _) h4)
    rw [abs_mul, abs_of_nonneg h0']
    exact mul_le_mul_of_nonneg_left (k _ ha) h0'

end HE
