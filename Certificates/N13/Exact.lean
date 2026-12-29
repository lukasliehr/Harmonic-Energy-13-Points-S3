module

public import N13.Data
public import HE.Orbit
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Thirteen points: the exact facts

`C13 n = cos (2 π n / 13)`, `S13 n = sin (2 π n / 13)`. The inner product of the points `i` and `j` is `f13 (i - j)` with
`f13 n = (C13 n + C13 (5 n)) / 2`, which depends only on the coset of `n` for the group `{1, 5, 8, 12}` modulo 13. So there are
three values `T13 0, T13 1, T13 2`, the roots of a cubic equation, and every point has four neighbours of every kind.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

noncomputable def θ13 : ℝ := 2 * Real.pi / 13
noncomputable def C13 (n : ℕ) : ℝ := Real.cos (n * θ13)
noncomputable def S13 (n : ℕ) : ℝ := Real.sin (n * θ13)

theorem C13_add (a b : ℕ) : C13 (a + b) = C13 a * C13 b - S13 a * S13 b := by
  unfold C13 S13
  push_cast
  rw [add_mul, Real.cos_add]

theorem S13_add (a b : ℕ) : S13 (a + b) = S13 a * C13 b + C13 a * S13 b := by
  unfold C13 S13
  push_cast
  rw [add_mul, Real.sin_add]

theorem C13_zero : C13 0 = 1 := by simp [C13]
theorem S13_zero : S13 0 = 0 := by simp [S13]

theorem sq13 (n : ℕ) : C13 n * C13 n + S13 n * S13 n = 1 := by
  have := Real.cos_sq_add_sin_sq (n * θ13)
  unfold C13 S13
  linarith

theorem per13 (n q : ℕ) : C13 (n + 13 * q) = C13 n ∧ S13 (n + 13 * q) = S13 n := by
  have e : ((n + 13 * q : ℕ) : ℝ) * θ13 = n * θ13 + q * (2 * Real.pi) := by
    unfold θ13
    push_cast
    ring
  unfold C13 S13
  rw [e]
  exact ⟨Real.cos_add_nat_mul_two_pi _ _, Real.sin_add_nat_mul_two_pi _ _⟩

theorem congr13 {n m : ℕ} (h : n % 13 = m % 13) : C13 n = C13 m ∧ S13 n = S13 m := by
  rw [← Nat.mod_add_div n 13, ← Nat.mod_add_div m 13, h]
  exact ⟨(per13 _ _).1.trans (per13 _ _).1.symm, (per13 _ _).2.trans (per13 _ _).2.symm⟩

theorem neg13 {n m : ℕ} (h : (n + m) % 13 = 0) : C13 n = C13 m ∧ S13 n = -S13 m := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  have hq' : (n : ℝ) + m = 13 * q := by exact_mod_cast hq
  have e : (n : ℝ) * θ13 = q * (2 * Real.pi) - m * θ13 := by
    unfold θ13
    linear_combination (2 * Real.pi / 13) * hq'
  unfold C13 S13
  rw [e]
  exact ⟨Real.cos_nat_mul_two_pi_sub _ _, Real.sin_nat_mul_two_pi_sub _ _⟩

/-! ## The inner products -/

noncomputable def f13 (n : ℕ) : ℝ := (C13 n + C13 (5 * n)) / 2

theorem f13_congr {n m : ℕ} (h : n % 13 = m % 13) : f13 n = f13 m := by
  unfold f13
  rw [(congr13 h).1, (congr13 (n := 5 * n) (m := 5 * m) (by omega)).1]

theorem f13_neg {n m : ℕ} (h : (n + m) % 13 = 0) : f13 n = f13 m := by
  unfold f13
  rw [(neg13 h).1, (neg13 (n := 5 * n) (m := 5 * m) (by omega)).1]

theorem f13_five (n : ℕ) : f13 (5 * n) = f13 n := by
  unfold f13
  rw [(neg13 (n := 5 * (5 * n)) (m := n) (by omega)).1]
  ring

theorem f13_zero : f13 0 = 1 := by
  unfold f13
  rw [mul_zero, C13_zero]
  norm_num

/-- The three representatives, and the four elements of their cosets. -/
def rep13 : ℕ → ℕ
  | 0 => 4 | 1 => 1 | _ => 2

def off13 (a t : ℕ) : ℕ :=
  match t with | 0 => rep13 a | 1 => 13 - rep13 a | 2 => 5 * rep13 a | _ => 65 - 5 * rep13 a

noncomputable def T13 (a : ℕ) : ℝ := f13 (rep13 a)

theorem rep13_le (a : ℕ) : rep13 a ≤ 13 := by
  unfold rep13
  split <;> decide

theorem f13_off {n a t : ℕ} (h : n % 13 = off13 a t % 13) : f13 n = T13 a := by
  rw [f13_congr h]
  have := rep13_le a
  unfold off13 T13
  split
  · rfl
  · exact f13_neg (by omega)
  · exact f13_five _
  · rw [← f13_five (rep13 a)]
    exact f13_neg (by omega)

theorem f13_mul (a b b' : ℕ) (h : (b + b') % 13 = 0) :
    f13 a * f13 b = (f13 (a + b) + f13 (a + b') + f13 (a + 5 * b) + f13 (a + 5 * b')) / 4 := by
  obtain ⟨h1, h2⟩ := neg13 (n := b') (m := b) (by omega)
  obtain ⟨h3, h4⟩ := neg13 (n := 5 * b') (m := 5 * b) (by omega)
  obtain ⟨h5, h6⟩ := neg13 (n := 5 * (5 * b)) (m := b) (by omega)
  obtain ⟨h7, h8⟩ := congr13 (n := 5 * (5 * b')) (m := b) (by omega)
  unfold f13
  simp only [mul_add, C13_add, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-! ## The points -/

noncomputable def x13 (n : ℕ) : Fin 4 → ℝ := ![C13 n, S13 n, C13 (5 * n), S13 (5 * n)]

theorem X13_eq (j : Fin 13) (k : Fin 4) : X13 j k = 1 / √2 * x13 j k := by
  have e1 : 2 * Real.pi * (j.val : ℝ) / 13 = j.val * θ13 := by unfold θ13; ring
  have e2 : 2 * Real.pi * (5 * (j.val : ℝ)) / 13 = ((5 * j.val : ℕ) : ℝ) * θ13 := by unfold θ13; push_cast; ring
  unfold X13 x13 C13 S13
  rw [e1, e2]
  fin_cases k <;> rfl

theorem half13 : 1 / √2 * (1 / √2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [div_mul_div_comm, this, one_mul]

theorem x13_congr {n m : ℕ} (h : n % 13 = m % 13) (k : Fin 4) : x13 n k = x13 m k := by
  unfold x13
  rw [(congr13 h).1, (congr13 h).2, (congr13 (n := 5 * n) (m := 5 * m) (by omega)).1, (congr13 (n := 5 * n) (m := 5 * m) (by omega)).2]

theorem x13_dot (i j j' : ℕ) (h : (j + j') % 13 = 0) : ∑ k, x13 i k * x13 j k = 2 * f13 (i + j') := by
  obtain ⟨h1, h2⟩ := neg13 (n := j') (m := j) (by omega)
  obtain ⟨h3, h4⟩ := neg13 (n := 5 * j') (m := 5 * j) (by omega)
  rw [Fin.sum_univ_four]
  unfold f13
  rw [mul_add, C13_add, C13_add, h1, h2, h3, h4]
  change C13 i * C13 j + S13 i * S13 j + C13 (5 * i) * C13 (5 * j) + S13 (5 * i) * S13 (5 * j) = _
  ring

theorem dot13 (i j : Fin 13) : ∑ k, X13 i k * X13 j k = f13 (i + (13 - j)) := by
  have h := x13_dot i j (13 - j) (by have := j.2; omega)
  have e : ∑ k, X13 i k * X13 j k = 1 / √2 * (1 / √2) * ∑ k, x13 i k * x13 j k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [X13_eq, X13_eq]
    ring
  rw [e, h, half13]
  ring

/-- The colours, and the cosets. -/
theorem gram13_ok : allBelow (fun i => allBelow (fun j => decide (i = j) || (decide (modelCol P13 i j < 3) &&
    !allBelow (fun t => !decide ((i + (13 - j)) % 13 = off13 (modelCol P13 i j) t % 13)) 4)) 13) 13 = true := by decide +kernel

theorem exists_of_allBelow {f : ℕ → Bool} : ∀ {n : ℕ}, (!allBelow (fun t => !f t) n) = true → ∃ t < n, f t = true
  | 0, h => by simp [allBelow] at h
  | n + 1, h => by
      cases hf : f n with
      | true => exact ⟨n, n.lt_succ_self, hf⟩
      | false =>
        have h' : (!allBelow (fun t => !f t) n) = true := by simpa [allBelow, hf] using h
        obtain ⟨t, h1, h2⟩ := exists_of_allBelow h'
        exact ⟨t, h1.trans n.lt_succ_self, h2⟩

theorem gram13 {i j : Fin 13} (h : i ≠ j) : modelCol P13 i j < 3 ∧ ∑ k, X13 i k * X13 j k = T13 (modelCol P13 i j) := by
  have h1 := allBelow_of gram13_ok i.2
  have h2 := allBelow_of h1 j.2
  rw [decide_eq_false fun e => h (Fin.ext e), Bool.false_or, Bool.and_eq_true] at h2
  obtain ⟨t, -, ht⟩ := exists_of_allBelow h2.2
  exact ⟨of_decide_eq_true h2.1, (dot13 i j).trans (f13_off (of_decide_eq_true ht))⟩

theorem onSphere13 : OnSphere X13 := fun i => by
  have h := dot13 i i
  rw [f13_congr (m := 0) (by have := i.2; omega), f13_zero] at h
  rw [← h]
  exact sum_congr rfl fun _ _ => sq _

/-! ## The sums over the neighbours -/

theorem class13_ok : allBelow (fun i => allBelow (fun a => allBelow (fun j =>
    decide ((if i ≠ j ∧ modelCol P13 i j = a then 1 else 0 : ℤ) = sumBelow (fun t => if (i + off13 a t) % 13 = j then 1 else 0) 4)) 13) 3) 13
    = true := by decide +kernel

theorem sum_nbr (i : Fin 13) (a : Fin 3) (g : ℕ → ℝ) :
    ∑ j : Fin 13 with i ≠ j ∧ modelCol P13 i j = a, g j = ∑ t : Fin 4, g ((i + off13 a t) % 13) := by
  have h1 := allBelow_of class13_ok i.2
  have h2 := allBelow_of h1 a.2
  have e : ∀ j : Fin 13, (if i ≠ j ∧ modelCol P13 i j = a then g j else 0)
      = ∑ t : Fin 4, if (i + off13 a t) % 13 = j then g j else 0 := fun j => by
    have h3 := of_decide_eq_true (allBelow_of h2 j.2)
    have h4 := congrArg (Int.cast (R := ℝ)) h3
    rw [sumBelow_eq] at h4
    have h5 : ∑ t : Fin 4, (if (i + off13 a t) % 13 = (j : ℕ) then g j else 0)
        = (∑ t : Fin 4, (((if (i + off13 a t) % 13 = (j : ℕ) then 1 else 0 : ℤ)) : ℝ)) * g j := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [h5, ← h4]
    by_cases h : i ≠ j ∧ modelCol P13 i j = a
    · rw [if_pos h, if_pos ⟨fun e => h.1 (Fin.ext e), h.2⟩, Int.cast_one, one_mul]
    · rw [if_neg h, if_neg fun e => h ⟨fun e' => e.1 (congrArg Fin.val e'), e.2⟩, Int.cast_zero, zero_mul]
  rw [sum_filter, sum_congr rfl fun j _ => e j, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have hm : (i + off13 a t) % 13 < 13 := Nat.mod_lt _ (by norm_num)
  rw [sum_eq_single (⟨_, hm⟩ : Fin 13) (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm)) (fun h => absurd (mem_univ _) h), if_pos rfl]

theorem x13_pair (i d d' : ℕ) (h : (d + d') % 13 = 0) (k : Fin 4) :
    x13 (i + d) k + x13 (i + d') k = 2 * (if (k : ℕ) < 2 then C13 d else C13 (5 * d)) * x13 i k := by
  obtain ⟨h1, h2⟩ := neg13 (n := d') (m := d) (by omega)
  obtain ⟨h3, h4⟩ := neg13 (n := 5 * d') (m := 5 * d) (by omega)
  fin_cases k
  · change C13 (i + d) + C13 (i + d') = 2 * C13 d * C13 i
    rw [C13_add, C13_add, h1, h2]; ring
  · change S13 (i + d) + S13 (i + d') = 2 * C13 d * S13 i
    rw [S13_add, S13_add, h1, h2]; ring
  · change C13 (5 * (i + d)) + C13 (5 * (i + d')) = 2 * C13 (5 * d) * C13 (5 * i)
    rw [mul_add, mul_add, C13_add, C13_add, h3, h4]; ring
  · change S13 (5 * (i + d)) + S13 (5 * (i + d')) = 2 * C13 (5 * d) * S13 (5 * i)
    rw [mul_add, mul_add, S13_add, S13_add, h3, h4]; ring

theorem class13 (i : Fin 13) (k : Fin 4) (a : Fin 3) :
    ∑ j : Fin 13 with i ≠ j ∧ modelCol P13 i j = a, X13 j k = ((4 : ℚ) : ℝ) * T13 a * X13 i k := by
  have h1 : ∑ j : Fin 13 with i ≠ j ∧ modelCol P13 i j = a, X13 j k
      = ∑ j : Fin 13 with i ≠ j ∧ modelCol P13 i j = a, 1 / √2 * x13 j k := sum_congr rfl fun j _ => X13_eq j k
  rw [h1, sum_nbr i a (fun n => 1 / √2 * x13 n k), ← mul_sum, X13_eq]
  have h2 : ∑ t : Fin 4, x13 ((i + off13 a t) % 13) k = 4 * T13 a * x13 i k := by
    rw [sum_congr rfl fun (t : Fin 4) _ => x13_congr (Nat.mod_mod (i + off13 a t) 13) k, Fin.sum_univ_four]
    have hr := rep13_le a
    change x13 (i + rep13 a) k + x13 (i + (13 - rep13 a)) k + x13 (i + 5 * rep13 a) k + x13 (i + (65 - 5 * rep13 a)) k = _
    have p1 := x13_pair i (rep13 a) (13 - rep13 a) (by omega) k
    have p2 := x13_pair i (5 * rep13 a) (65 - 5 * rep13 a) (by omega) k
    have p3 := (neg13 (n := 5 * (5 * rep13 a)) (m := rep13 a) (by omega)).1
    rw [add_assoc, p1, p2, p3]
    unfold T13 f13
    split_ifs <;> ring
  rw [h2]
  push_cast
  ring

theorem count13 (i : Fin 13) (a : Fin 3) : ((univ.filter fun j : Fin 13 => i ≠ j ∧ modelCol P13 i j = a).card : ℚ) = 4 := by
  have h := sum_nbr i a (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-! ## The sums over all points -/

theorem sum13 {m : ℕ} (hm : Nat.Coprime m 13) : ∑ j : Fin 13, C13 (m * j) = 0 ∧ ∑ j : Fin 13, S13 (m * j) = 0 := by
  have h1 := ((Complex.isPrimitiveRoot_exp 13 (by norm_num)).pow_of_coprime m hm).geom_sum_eq_zero (by norm_num)
  rw [← Fin.sum_univ_eq_sum_range (fun i => (Complex.exp (2 * Real.pi * Complex.I / (13 : ℕ)) ^ m) ^ i) 13] at h1
  have h2 : ∀ j : Fin 13, (Complex.exp (2 * Real.pi * Complex.I / (13 : ℕ)) ^ m) ^ (j : ℕ) = (C13 (m * j) : ℂ) + (S13 (m * j) : ℂ) * Complex.I := fun j => by
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have e : ((m * j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (13 : ℕ)) = (((m * j : ℕ) * θ13 : ℝ) : ℂ) * Complex.I := by
      unfold θ13
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rfl
  simp only [h2] at h1
  rw [sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum] at h1
  constructor
  · have := congrArg Complex.re h1
    simpa using this
  · have := congrArg Complex.im h1
    simpa using this

/-- A combination of these functions: only the constant remains. -/
theorem lin13 {g : ℕ → ℝ} (d a b c e a' b' c' e' : ℝ) (h : ∀ j, g j = d + a * C13 (2 * j) + b * C13 (6 * j) + c * C13 (17 * j) + e * C13 (10 * j)
    + a' * S13 (2 * j) + b' * S13 (6 * j) + c' * S13 (17 * j) + e' * S13 (10 * j)) : ∑ j : Fin 13, g j = 13 * d := by
  simp only [h, sum_add_distrib, ← mul_sum]
  rw [(sum13 (m := 2) (by decide)).1, (sum13 (m := 6) (by decide)).1, (sum13 (m := 17) (by decide)).1, (sum13 (m := 10) (by decide)).1,
    (sum13 (m := 2) (by decide)).2, (sum13 (m := 6) (by decide)).2, (sum13 (m := 17) (by decide)).2, (sum13 (m := 10) (by decide)).2]
  simp

theorem mult13 (j : ℕ) : (C13 (2 * j) = C13 j * C13 j - S13 j * S13 j ∧ S13 (2 * j) = 2 * (S13 j * C13 j)) ∧
    (C13 (6 * j) = C13 j * C13 (5 * j) - S13 j * S13 (5 * j) ∧ S13 (6 * j) = S13 j * C13 (5 * j) + C13 j * S13 (5 * j)) ∧
    (C13 (17 * j) = C13 j * C13 (5 * j) + S13 j * S13 (5 * j) ∧ S13 (17 * j) = S13 (5 * j) * C13 j - C13 (5 * j) * S13 j) ∧
    (C13 (10 * j) = C13 (5 * j) * C13 (5 * j) - S13 (5 * j) * S13 (5 * j) ∧ S13 (10 * j) = 2 * (S13 (5 * j) * C13 (5 * j))) := by
  obtain ⟨h1, h2⟩ := neg13 (n := 12 * j) (m := j) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * j = j + j by ring, C13_add, S13_add]
    exact ⟨rfl, by ring⟩
  · rw [show 6 * j = j + 5 * j by ring, C13_add, S13_add]
    exact ⟨rfl, rfl⟩
  · rw [show 17 * j = 5 * j + 12 * j by ring, C13_add, S13_add, h1, h2]
    constructor <;> ring
  · rw [show 10 * j = 5 * j + 5 * j by ring, C13_add, S13_add]
    exact ⟨rfl, by ring⟩

theorem dual13' {k l : Fin 4} (h : k ≤ l) : ∑ j : Fin 13, x13 j k * x13 j l = 13 * (if k = l then 1 / 2 else 0) := by
  fin_cases k <;> fin_cases l <;> first
    | exact absurd h (by decide)
    | skip
  · refine lin13 (g := fun j => C13 j * C13 j) _ (1 / 2) 0 0 0 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [a1, if_pos rfl]; linear_combination (1 / 2) * sq13 j
  · refine lin13 (g := fun j => C13 j * S13 j) _ 0 0 0 0 (1 / 2) 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [a2, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => C13 j * C13 (5 * j)) _ 0 (1 / 2) (1 / 2) 0 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [b1, c1, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => C13 j * S13 (5 * j)) _ 0 0 0 0 0 (1 / 2) (1 / 2) 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [b2, c2, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => S13 j * S13 j) _ (-1 / 2) 0 0 0 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [a1, if_pos rfl]; linear_combination (1 / 2) * sq13 j
  · refine lin13 (g := fun j => S13 j * C13 (5 * j)) _ 0 0 0 0 0 (1 / 2) (-1 / 2) 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [b2, c2, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => S13 j * S13 (5 * j)) _ 0 (-1 / 2) (1 / 2) 0 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [b1, c1, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => C13 (5 * j) * C13 (5 * j)) _ 0 0 0 (1 / 2) 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [d1, if_pos rfl]; linear_combination (1 / 2) * sq13 (5 * j)
  · refine lin13 (g := fun j => C13 (5 * j) * S13 (5 * j)) _ 0 0 0 0 0 0 0 (1 / 2) fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [d2, if_neg (by decide)]; ring
  · refine lin13 (g := fun j => S13 (5 * j) * S13 (5 * j)) _ 0 0 0 (-1 / 2) 0 0 0 0 fun j => ?_
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := mult13 j
    rw [d1, if_pos rfl]; linear_combination (1 / 2) * sq13 (5 * j)

theorem dual13 (k l : Fin 4) : ∑ j : Fin 13, X13 j k * X13 j l = if k = l then 13 / 4 else 0 := by
  have e : ∑ j : Fin 13, X13 j k * X13 j l = 1 / √2 * (1 / √2) * ∑ j : Fin 13, x13 j k * x13 j l := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [X13_eq, X13_eq]
    ring
  rw [e, half13]
  rcases le_total k l with h | h
  · rw [dual13' h]
    split_ifs <;> norm_num
  · rw [sum_congr rfl fun (j : Fin 13) _ => mul_comm (x13 j k) (x13 j l), dual13' h]
    by_cases hkl : k = l
    · rw [if_pos hkl, if_pos hkl.symm]; norm_num
    · rw [if_neg hkl, if_neg (Ne.symm hkl)]; norm_num

/-! ## The cubic equation -/

theorem e1_13 : T13 0 + T13 1 + T13 2 = -1 / 4 := by
  have h0 := (sum13 (m := 1) (by decide)).1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, one_mul] at h0
  change C13 0 + (C13 1 + (C13 2 + (C13 3 + (C13 4 + (C13 5 + (C13 6 + (C13 7 + (C13 8 + (C13 9 + (C13 10 + (C13 11 + (C13 12 + 0)))))))))))) = 0 at h0
  rw [C13_zero, (neg13 (n := 12) (m := 1) rfl).1, (neg13 (n := 11) (m := 2) rfl).1, (neg13 (n := 10) (m := 3) rfl).1,
    (neg13 (n := 9) (m := 4) rfl).1, (neg13 (n := 8) (m := 5) rfl).1, (neg13 (n := 7) (m := 6) rfl).1] at h0
  have t0 : T13 0 = (C13 4 + C13 6) / 2 := by
    change (C13 4 + C13 20) / 2 = _
    rw [(neg13 (n := 20) (m := 6) rfl).1]
  have t1 : T13 1 = (C13 1 + C13 5) / 2 := rfl
  have t2 : T13 2 = (C13 2 + C13 3) / 2 := by
    change (C13 2 + C13 10) / 2 = _
    rw [(neg13 (n := 10) (m := 3) rfl).1]
  rw [t0, t1, t2]
  linarith

theorem m01_13 : T13 0 * T13 1 = (T13 0 + 2 * T13 1 + T13 2) / 4 := by
  change f13 4 * f13 1 = _
  rw [f13_mul 4 1 12 rfl, f13_off (n := 4 + 1) (a := 1) (t := 2) rfl, f13_off (n := 4 + 12) (a := 2) (t := 3) rfl,
    f13_off (n := 4 + 5 * 1) (a := 0) (t := 1) rfl, f13_off (n := 4 + 5 * 12) (a := 1) (t := 1) rfl]
  ring

theorem m02_13 : T13 0 * T13 2 = (2 * T13 0 + T13 1 + T13 2) / 4 := by
  change f13 4 * f13 2 = _
  rw [f13_mul 4 2 11 rfl, f13_off (n := 4 + 2) (a := 0) (t := 3) rfl, f13_off (n := 4 + 11) (a := 2) (t := 0) rfl,
    f13_off (n := 4 + 5 * 2) (a := 1) (t := 0) rfl, f13_off (n := 4 + 5 * 11) (a := 0) (t := 2) rfl]
  ring

theorem m12_13 : T13 1 * T13 2 = (T13 0 + T13 1 + 2 * T13 2) / 4 := by
  change f13 1 * f13 2 = _
  rw [f13_mul 1 2 11 rfl, f13_off (n := 1 + 2) (a := 2) (t := 3) rfl, f13_off (n := 1 + 11) (a := 1) (t := 1) rfl,
    f13_off (n := 1 + 5 * 2) (a := 2) (t := 1) rfl, f13_off (n := 1 + 5 * 11) (a := 0) (t := 0) rfl]
  ring

theorem m22_13 : T13 2 * T13 2 = (1 + T13 0 + 2 * T13 1) / 4 := by
  change f13 2 * f13 2 = _
  rw [f13_mul 2 2 11 rfl, f13_off (n := 2 + 2) (a := 0) (t := 0) rfl, f13_congr (n := 2 + 11) (m := 0) rfl, f13_zero,
    f13_off (n := 2 + 5 * 2) (a := 1) (t := 1) rfl, f13_off (n := 2 + 5 * 11) (a := 1) (t := 2) rfl]
  ring

theorem e2_13 : T13 0 * T13 1 + T13 0 * T13 2 + T13 1 * T13 2 = -1 / 4 := by
  rw [m01_13, m02_13, m12_13]
  linarith [e1_13]

theorem e3_13 : T13 0 * T13 1 * T13 2 = -1 / 64 := by
  have h1 : T13 0 * T13 1 * T13 2 = (T13 0 * T13 2 + 2 * (T13 1 * T13 2) + T13 2 * T13 2) / 4 := by
    rw [m01_13]; ring
  rw [h1, m02_13, m12_13, m22_13]
  linarith [e1_13]

end HE
