module

public import HE.FourPointModSound
public import HE.FourPointWedgeSum

/-!
# The value of the wedge blocks

The sum of the wedge blocks over the permutations of the four points consists of the kernels at three images with four points and of a
polynomial in three variables, the shares of the pairs with a common point. `ff_eq` identifies this polynomial with a list of coefficients, from
one value; `symm_wedP` is the sum.
-/

@[expose] public section

namespace HE.FP

open MvPolynomial

/-! ## Bounds -/

section relation

variable {A B : Type} [CommRing A] [Add B] [Mul B] [Sub B] [IntCast B] {r : A → B → Prop} (h : Rl r) {t : Tb A} {t' : Tb B}

include h

theorem Rl.wAllT (ht : ∀ i j, r (t i j) (t' i j)) {Mx : ℕ} {l : List WB} (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) :
    r (wAll l t) (wAllT Mx l t') := by
  refine h.sum l fun B hB => h.sum _ fun c _ => h.ip_map _ _ (h.lcd (h.pw (ht _ _)) _ _ _) fun row =>
    h.ip_map _ _ (fun T => ?_) (h.lcd (h.pw (ht _ _)) _ _ _)
  rw [kv_eq]
  exact h.sum _ fun x _ => h.mul (h.cst _) (g3_spec (h.sr (h.wd ht)) (hM B hB) _ _ _).1

theorem Rl.ffT (ht : ∀ σ ∈ [mk4 0 1 0 2, mk4 0 1 0 1], ∀ i j, r (act t σ i j) (act t' σ i j)) (N : ℕ) {Mx : ℕ} {l : List WB}
    (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) : r (ff N l t) (ffT N Mx l t') :=
  h.add (h.mul (h.cst _) (h.wAllT (ht _ (by simp)) hM)) (h.mul (h.cst _) (h.wAllT (ht _ (by simp)) hM))

theorem Rl.pvl {α : Type} {f : α → A} {g : α → B} (H : ∀ x, r (f x) (g x)) {x : A} {y : B} (hx : r x y) : ∀ l, r (pvl f x l) (pvl g y l)
  | [] => h.cst 0
  | a :: l => h.add (H a) (h.mul hx (pvl H hx l))

theorem Rl.p3 {x y z : A} {x' y' z' : B} (hx : r x x') (hy : r y y') (hz : r z z') (L : List (List (List ℤ))) : r (p3 L x y z) (p3 L x' y' z') :=
  h.pvl (h.pvl (h.pvl h.cst hz) hy) hx L

end relation

/-- The values of the bounds: `n Q ^ d`. -/
theorem Rl_abs {Q : ℕ} (hQ : 1 ≤ Q) : Rl (fun (x : ℤ) (y : Bd) => |x| ≤ y.n * (Q : ℤ) ^ y.d) := by
  have hQ' : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  have key : ∀ {x y : ℤ} {x' y' : Bd}, |x| ≤ x'.n * (Q : ℤ) ^ x'.d → |y| ≤ y'.n * (Q : ℤ) ^ y'.d →
      |x| + |y| ≤ ((x'.n + y'.n : ℕ) : ℤ) * (Q : ℤ) ^ max x'.d y'.d := by
    intro x y x' y' h₁ h₂
    have a : (Q : ℤ) ^ x'.d ≤ (Q : ℤ) ^ max x'.d y'.d := pow_le_pow_right₀ hQ' (le_max_left _ _)
    have b : (Q : ℤ) ^ y'.d ≤ (Q : ℤ) ^ max x'.d y'.d := pow_le_pow_right₀ hQ' (le_max_right _ _)
    push_cast
    have a' := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg x'.n)
    have b' := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg y'.n)
    linarith
  refine ⟨fun h₁ h₂ => (abs_add_le _ _).trans (key h₁ h₂), fun h₁ h₂ => (abs_sub _ _).trans (key h₁ h₂), ?_, fun z => ?_⟩
  · intro x y x' y' h₁ h₂
    have h : |x * y| ≤ (x'.n * (Q : ℤ) ^ x'.d) * (y'.n * (Q : ℤ) ^ y'.d) := by
      rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    change _ ≤ ((x'.n * y'.n : ℕ) : ℤ) * (Q : ℤ) ^ (bif Nat.beq (x'.n * y'.n) 0 then 0 else x'.d + y'.d)
    refine h.trans (le_of_eq ?_)
    cases h0 : Nat.beq (x'.n * y'.n) 0 with
    | true =>
      have e : ((x'.n * y'.n : ℕ) : ℤ) = 0 := by rw [Nat.eq_of_beq_eq_true h0]; rfl
      have : (x'.n : ℤ) * (Q : ℤ) ^ x'.d * (y'.n * (Q : ℤ) ^ y'.d) = ((x'.n * y'.n : ℕ) : ℤ) * ((Q : ℤ) ^ x'.d * (Q : ℤ) ^ y'.d) := by push_cast; ring
      rw [this, e, zero_mul, zero_mul]
    | false =>
      simp only [cond_false]
      rw [pow_add]; push_cast; ring
  · change |((z : ℤ) : ℤ)| ≤ ((z.natAbs : ℕ) : ℤ) * (Q : ℤ) ^ 0
    rw [Int.natCast_natAbs, pow_zero, mul_one]

/-! ## Symmetry -/

section symmetry

variable {A : Type} [CommRing A]

theorem wedK_exchange (B : WB) {t : Tb A} (ht : IsTb t) : wedK B (act t (mk4 2 3 0 1)) = wedK B t := by
  unfold wedK
  simp only [wK_exchange _ _ _ _ ht]
  refine congrArg sumA (List.map_congr_left fun c _ => ?_)
  exact ip_swap (fun a b => wK B.n B.m b a t) (List.range c.length) _ _ (List.range c.length)

theorem wedQ_int {B : WB} (hB : B.ok = true) {t : Tb ℤ} (ht : IsTb t) {σ : Fin 4 → Fin 4} (h : wedK B (act t σ) = wedK B t) :
    wedQ B (act t σ) = wedQ B t := by
  have h0 : (B.g : ℤ) ≠ 0 := by
    have := hB
    rw [WB.ok, Bool.and_eq_true] at this
    have h : 0 < B.g := Nat.le_of_ble_eq_true this.1
    exact_mod_cast h.ne'
  refine mul_left_cancel₀ h0 ?_
  have a := wedQ_scale hB ht
  have b := wedQ_scale hB (ht.act σ)
  simp only [Int.cast_id] at a b
  rw [a, b, h]

theorem wedQ_H8 {B : WB} (hB : B.ok = true) {t : Tb ℤ} (ht : IsTb t) : ∀ h ∈ H8, wedQ B (act t h) = wedQ B t := by
  have h1 : ∀ s : Tb ℤ, IsTb s → wedK B (act s (mk4 1 0 2 3)) = wedK B s := fun s hs => wedK_swap B hs
  have h2 : ∀ s : Tb ℤ, IsTb s → wedK B (act s (mk4 0 1 3 2)) = wedK B s := fun s hs => wedK_swap' B hs
  have h3 : ∀ s : Tb ℤ, IsTb s → wedK B (act s (mk4 2 3 0 1)) = wedK B s := fun s hs => wedK_exchange B hs
  intro h hh
  refine wedQ_int hB ht ?_
  simp only [H8, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mk4_id]; rfl
  · exact h2 t ht
  · exact h1 t ht
  · rw [← act_mk t (mk4 0 1 3 2) (mk4 1 0 2 3) (mk4 1 0 3 2) (by decide), h1 _ (ht.act _), h2 t ht]
  · exact h3 t ht
  · rw [← act_mk t (mk4 2 3 0 1) (mk4 1 0 2 3) (mk4 3 2 0 1) (by decide), h1 _ (ht.act _), h3 t ht]
  · rw [← act_mk t (mk4 2 3 0 1) (mk4 0 1 3 2) (mk4 2 3 1 0) (by decide), h2 _ (ht.act _), h3 t ht]
  · rw [← act_mk t (mk4 2 3 1 0) (mk4 1 0 2 3) (mk4 3 2 1 0) (by decide), h1 _ (ht.act _),
      ← act_mk t (mk4 2 3 0 1) (mk4 0 1 3 2) (mk4 2 3 1 0) (by decide), h2 _ (ht.act _), h3 t ht]

theorem wAll_H8 {l : List WB} (hl : ∀ B ∈ l, B.ok = true) {t : Tb ℤ} (ht : IsTb t) : ∀ h ∈ H8, wAll l (act t h) = wAll l t := fun h hh =>
  congrArg sumA (List.map_congr_left fun B hB => wedQ_H8 (hl B hB) ht h hh)

/-- The sum over the permutations needs three images. -/
theorem symm_wAll {l : List WB} (hl : ∀ B ∈ l, B.ok = true) {t : Tb ℤ} (ht : IsTb t) :
    symm (wAll l) t = 8 * (rep3.map fun g => wAll l (act t g)).sum := by
  rw [symm_coset (wAll l) t rep3 H8 rep3_perm fun h hh g => by rw [← act_act]; exact wAll_H8 hl (ht.act g) h hh]
  norm_num [H8]

/-- The shares of the pairs. -/
theorem sum_wedP (N : ℕ) (l : List WB) (t : Tb A) :
    sumA (l.map fun B => wedP N B t) = ((((N - 3) * (N - 2) : ℕ) : ℤ) : A) * wAll l t + ff N l t := by
  unfold ff wAll wedP
  rw [mul_sumA, mul_sumA, mul_sumA]
  simp only [sumA_eq]
  rw [List.sum_map_add, List.sum_map_add, add_assoc]

/-- **The sum of the wedge blocks over the permutations.** -/
theorem symm_wedP (N : ℕ) {l : List WB} (hl : ∀ B ∈ l, B.ok = true) {t : Tb ℤ} (ht : IsTb t) :
    sumA (l.map fun B => symm (wedP N B) t) = (((N - 3) * (N - 2) : ℕ) : ℤ) * (8 * (rep3.map fun g => wAll l (act t g)).sum) + symm (ff N l) t := by
  rw [← symm_sumA, show (fun t : Tb ℤ => sumA (l.map fun B => wedP N B t)) = fun t => (((N - 3) * (N - 2) : ℕ) : ℤ) * wAll l t + ff N l t from
    funext fun t => by rw [sum_wedP, Int.cast_id], ← symm_wAll hl ht]
  unfold symm
  rw [mul_sumA]
  simp only [sumA_eq]
  rw [← List.sum_map_add]

end symmetry

/-! ## The polynomial in three variables -/

/-- A table that depends on three variables. -/
def tt3 {A : Type} [IntCast A] (x y z : A) : Tb A := fun i j =>
  if i = j then ((1 : ℤ) : A) else match edge i j with | 0 => x | 1 => y | 3 => z | _ => ((0 : ℤ) : A)

theorem tt3_rel {A B : Type} [Add A] [Mul A] [Sub A] [IntCast A] [Add B] [Mul B] [Sub B] [IntCast B] {r : A → B → Prop} (h : Rl r) {x y z : A}
    {x' y' z' : B} (hx : r x x') (hy : r y y') (hz : r z z') : ∀ i j, r (tt3 x y z i j) (tt3 x' y' z' i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h.cst 1 | exact h.cst 0 | exact hx | exact hy | exact hz

theorem act_tbB : ∀ σ ∈ [mk4 0 1 0 2, mk4 0 1 0 1], act tbB σ = act (tt3 (⟨1, 1⟩ : Bd) ⟨1, 1⟩ ⟨1, 1⟩) σ := by
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem act_tt3 {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) : ∀ σ ∈ [mk4 0 1 0 2, mk4 0 1 0 1],
    act t σ = act (tt3 (t 0 1) (t 0 2) (t 1 2)) σ := by
  have h1 := ht.symm 1 0
  have h2 := ht.symm 2 0
  have h3 := ht.symm 2 1
  have o := ht.one
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [act, mk4, tt3, edge, h1, h2, h3, o]

theorem ff_tt3 {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) (N : ℕ) (l : List WB) :
    ff N l t = ff N l (tt3 (t 0 1) (t 0 2) (t 1 2)) := by
  unfold ff
  rw [act_tt3 ht _ (by simp), act_tt3 ht (mk4 0 1 0 1) (by simp)]

/-- The weights that separate all exponents of degree at most `18`. -/
def e19 : E6 := ⟨1, 19, 6859, 361, 130321, 2476099⟩

theorem slot_e19 {m m' : Fin 6 →₀ ℕ} (h : (m.sum fun _ n => n) ≤ 18) (h' : (m'.sum fun _ n => n) ≤ 18) (e : slot e19 m = slot e19 m') : m = m' := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_six] at h h'
  have a : ∀ n : Fin 6 →₀ ℕ, slot e19 n = n 0 * 1 + n 1 * 19 + n 2 * 6859 + n 3 * 361 + n 4 * 130321 + n 5 * 2476099 := fun n => by
    unfold slot; rw [Fin.sum_univ_six]; rfl
  have k : ∀ {x y u v : ℕ}, x ≤ 18 → y ≤ 18 → x + 19 * u = y + 19 * v → x = y ∧ u = v := by omega
  have e' : m 0 + 19 * (m 1 + 19 * (m 3 + 19 * (m 2 + 19 * (m 4 + 19 * m 5))))
      = m' 0 + 19 * (m' 1 + 19 * (m' 3 + 19 * (m' 2 + 19 * (m' 4 + 19 * m' 5)))) := by rw [a, a] at e; linarith
  obtain ⟨e0, e'⟩ := k (by omega) (by omega) e'
  obtain ⟨e1, e'⟩ := k (by omega) (by omega) e'
  obtain ⟨e3, e'⟩ := k (by omega) (by omega) e'
  obtain ⟨e2, e'⟩ := k (by omega) (by omega) e'
  obtain ⟨e4, e5⟩ := k (by omega) (by omega) e'
  ext p
  fin_cases p
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

/-- A polynomial of degree at most `18` that vanishes at one point is zero. -/
theorem eq_zero_of_eval {R : P6} {b : ℕ} (hb : 1 ≤ b) (hd : R.totalDegree ≤ 18) (hn : nrm R < 2 ^ b)
    (h : eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) R = 0) : R = 0 := by
  classical
  have h1 : ∀ w, slotSum e19 R w = 0 := fun w => by
    have := slotSum_le (δ := 0) (k := 0) hb e19 R (by simpa using hn) (by rw [h]; simp [digI, digB]) w
    exact abs_eq_zero.1 (le_antisymm (by simpa using this) (abs_nonneg _))
  have hs : ∀ m ∈ R.support, (m.sum fun _ n => n) ≤ 18 := fun m hm => (le_totalDegree hm).trans hd
  ext m
  rw [coeff_zero]
  by_contra hm
  have hm' := mem_support_iff.2 hm
  have h2 := h1 (slot e19 m)
  have h3 := Finset.sum_eq_single_of_mem (s := R.support.filter fun n : Fin 6 →₀ ℕ => slot e19 n = slot e19 m) (f := fun n => coeff n R) m
    (Finset.mem_filter.2 ⟨hm', rfl⟩) fun m' hm1 hne => by
      rw [Finset.mem_filter] at hm1
      exact absurd (slot_e19 (hs m' hm1.1) (hs m hm') hm1.2) hne
  rw [slotSum, h3] at h2
  exact hm h2

/-- The bounds for the polynomial in three variables and its list of coefficients. -/
def ffB (N Mx : ℕ) (l : List WB) (L : List (List (List ℤ))) : Bd := ffT N Mx l tbB - p3 L ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩

/-- **The polynomial in three variables is given by its value at one point.** -/
theorem ff_eq {N Mx b : ℕ} {l : List WB} {L : List (List (List ℤ))} (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) (hb : 1 ≤ b)
    (hd : (ffB N Mx l L).d ≤ 18) (hn : (ffB N Mx l L).n < 2 ^ b)
    (hv : ff N l (Tab b e19) = p3 L (pt b 1) (pt b 19) (pt b 361)) {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) :
    ff N l t = p3 L (t 0 1) (t 0 2) (t 1 2) := by
  let T : Tb P6 := tt3 (X 0) (X 1) (X 3)
  let R : P6 := ff N l T - p3 L (X 0) (X 1) (X 3)
  have hX : ∀ p : Fin 6, nrm (X p : P6) ≤ ((⟨1, 1⟩ : Bd).n : ℕ) ∧ (X p : P6).totalDegree ≤ (⟨1, 1⟩ : Bd).d := fun p =>
    ⟨(nrm_monomial _ _).trans (by norm_num), by rw [totalDegree_X]⟩
  have hB : nrm R ≤ (ffB N Mx l L).n ∧ R.totalDegree ≤ (ffB N Mx l L).d := by
    have a : nrm (p3 L (X 0) (X 1) (X 3) : P6) ≤ (p3 L (⟨1, 1⟩ : Bd) ⟨1, 1⟩ ⟨1, 1⟩).n ∧
        (p3 L (X 0) (X 1) (X 3) : P6).totalDegree ≤ (p3 L (⟨1, 1⟩ : Bd) ⟨1, 1⟩ ⟨1, 1⟩).d := Rl_bd.p3 (hX 0) (hX 1) (hX 3) L
    refine Rl_bd.sub (y' := p3 L (⟨1, 1⟩ : Bd) ⟨1, 1⟩ ⟨1, 1⟩) (Rl_bd.ffT (t := T) (t' := tbB) ?_ N hM) a
    intro σ hσ i j
    rw [act_tbB σ hσ]
    exact tt3_rel Rl_bd (hX 0) (hX 1) (hX 3) _ _
  have hR : R = 0 := by
    refine eq_zero_of_eval hb (hB.2.trans hd) (lt_of_le_of_lt hB.1 (by exact_mod_cast hn)) ?_
    have hp : ∀ x, ((2 ^ b : ℤ) ^ x) = pt b x := fun x => by rw [pt_eq, pow_mul]
    have F := Rl.ofHom (eval fun p => (2 ^ b : ℤ) ^ e19.fn p)
    have x0 : eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (X 0 : P6) = pt b 1 := by rw [eval_X]; exact hp 1
    have x1 : eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (X 1 : P6) = pt b 19 := by rw [eval_X]; exact hp 19
    have x3 : eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (X 3 : P6) = pt b 361 := by rw [eval_X]; exact hp 361
    have e2 := F.p3 x0 x1 x3 L
    have hT : ∀ i j, eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (T i j) = tt3 (pt b 1) (pt b 19) (pt b 361) i j := tt3_rel F x0 x1 x3
    have ew : ∀ t : Tb P6, ∀ s : Tb ℤ, (∀ i j, eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (t i j) = s i j) →
        eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (wAll l t) = wAll l s := fun t s h => F.sum l fun B _ => F.wedQ h B
    have e1 : eval (fun p => (2 ^ b : ℤ) ^ e19.fn p) (ff N l T) = ff N l (tt3 (pt b 1) (pt b 19) (pt b 361)) :=
      F.add (F.mul (F.cst _) (ew _ _ fun _ _ => hT _ _)) (F.mul (F.cst _) (ew _ _ fun _ _ => hT _ _))
    have e3 := ff_tt3 (isTb_Tab b e19) N l
    rw [map_sub, e1, e2, ← hv, e3]
    exact sub_self _
  have F := Rl.ofHom ((aeval fun p : Fin 6 => match p with | 0 => t 0 1 | 1 => t 0 2 | 3 => t 1 2 | _ => 0 : P6 →ₐ[ℤ] A) : P6 →+* A)
  let f : P6 →+* A := ((aeval fun p : Fin 6 => match p with | 0 => t 0 1 | 1 => t 0 2 | 3 => t 1 2 | _ => 0 : P6 →ₐ[ℤ] A) : P6 →+* A)
  have x0 : f (X 0) = t 0 1 := aeval_X _ _
  have x1 : f (X 1) = t 0 2 := aeval_X _ _
  have x3 : f (X 3) = t 1 2 := aeval_X _ _
  have hT : ∀ i j, f (T i j) = tt3 (t 0 1) (t 0 2) (t 1 2) i j := tt3_rel F x0 x1 x3
  have ew : ∀ u : Tb P6, ∀ s : Tb A, (∀ i j, f (u i j) = s i j) → f (wAll l u) = wAll l s := fun u s h => F.sum l fun B _ => F.wedQ h B
  have e1 : f (ff N l T) = ff N l (tt3 (t 0 1) (t 0 2) (t 1 2)) :=
    F.add (F.mul (F.cst _) (ew _ _ fun _ _ => hT _ _)) (F.mul (F.cst _) (ew _ _ fun _ _ => hT _ _))
  have e2 : f (p3 L (X 0) (X 1) (X 3)) = p3 L (t 0 1) (t 0 2) (t 1 2) := F.p3 x0 x1 x3 L
  have e4 : f R = 0 := by rw [hR, map_zero]
  rw [map_sub, e1, e2, ← ff_tt3 ht N l] at e4
  exact sub_eq_zero.1 e4

/-! ## Evaluation at powers of two -/

theorem shl_eq (x : ℤ) (k : ℕ) : shl x k = 2 ^ k * x := by
  cases x with
  | ofNat n =>
    change ((n <<< k : ℕ) : ℤ) = 2 ^ k * (n : ℤ)
    rw [Nat.shiftLeft_eq]; push_cast; ring
  | negSucc n =>
    change Int.negOfNat ((n + 1) <<< k) = _
    rw [Int.negOfNat_eq, Nat.shiftLeft_eq, Int.negSucc_eq]
    change -(((n + 1) * 2 ^ k : ℕ) : ℤ) = _
    push_cast; ring

theorem pvS_eq {α : Type} (f : α → ℤ) (k : ℕ) : ∀ l : List α, pvS f k l = pvl f (2 ^ k) l
  | [] => rfl
  | a :: l => by rw [pvS, pvl, shl_eq, pvS_eq f k l]

theorem p3S_eq (L : List (List (List ℤ))) (b i j k : ℕ) : p3S L b i j k = p3 L (pt b i) (pt b j) (pt b k) := by
  have h1 : pvS (fun c : ℤ => c) (Nat.mul b k) = pvl (fun c : ℤ => ((c : ℤ) : ℤ)) (pt b k) := funext fun l => by rw [pvS_eq, pt_eq]; rfl
  have h2 : ∀ f : List ℤ → ℤ, pvS f (Nat.mul b j) = pvl f (pt b j) := fun f => funext fun l => by rw [pvS_eq, pt_eq]; rfl
  unfold p3S p3
  rw [h1, h2, pvS_eq, pt_eq]
  rfl

/-- The sum of the polynomial in three variables over the permutations. -/
theorem symm_ff {N : ℕ} {l : List WB} {L : List (List (List ℤ))} (h : ∀ t : Tb ℤ, IsTb t → ff N l t = p3 L (t 0 1) (t 0 2) (t 1 2)) (b : ℕ) (e : E6) :
    symm (ff N l) (Tab b e) = sumA (S4.map (p3E L b e)) := by
  unfold symm
  refine congrArg sumA (List.map_congr_left fun σ _ => ?_)
  rw [h _ ((isTb_Tab b e).act σ), p3E, p3S_eq]
  rfl

end HE.FP
