module

public import HE.FourPointWedgeValue
public import HE.FourPointMain

/-!
# The value of the identity from its parts

`w3_cg`, `f_cg`: the wedge blocks modulo `2 ^ K - 1`, from the numbers that the kernel computes. `w3_eq`, `f_eq`: the exact values from all moduli.
`small_of`: the exact values of all parts give the bound for the coefficients of the difference of the two sides of the identity.
-/

@[expose] public section

namespace HE.FP

/-! ## One modulus -/

theorem gd_common {t : Tb ℤ} (ht : IsTb t) : ∀ σ ∈ [mk4 0 1 0 2, mk4 0 1 0 1], (wd (act t σ)).D = 0 := by
  have h1 := ht.symm 1 0
  have o := ht.one
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl
  · simp only [wd, act, mk4, gdet, h1, o]
    push_cast
    ring
  · simp only [wd, act, mk4, gdet, h1, o]
    push_cast
    ring

/-- The three images with four points, modulo `2 ^ K - 1`. -/
theorem w3_cg {K b Mx D r0 r1 r2 : ℕ} {e : E6} {l : List WB} {W : ℤ} (hK : Nat.ble 1 K = true) (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx)
    (hD : isRes (2 ^ K - 1) (gd (Tab b e)) D = true)
    (h0 : isRes (2 ^ K - 1) (wed2 K (2 ^ K - 1) ((2 ^ K - 1) * 2 ^ (K + 8)) b Mx D e (mk4 0 1 2 3) l) r0 = true)
    (h1 : isRes (2 ^ K - 1) (wed2 K (2 ^ K - 1) ((2 ^ K - 1) * 2 ^ (K + 8)) b Mx D e (mk4 0 2 1 3) l) r1 = true)
    (h2 : isRes (2 ^ K - 1) (wed2 K (2 ^ K - 1) ((2 ^ K - 1) * 2 ^ (K + 8)) b Mx D e (mk4 0 3 1 2) l) r2 = true)
    (hs : isRes (2 ^ K - 1) (W - ((r0 + (r1 + r2) : ℕ) : ℤ)) 0 = true) : Cg K (sumA (rep3.map fun g => wAll l (act (Tab b e) g))) W := by
  have hK := Nat.le_of_ble_eq_true hK
  have hZ : (2 ^ K - 1) ∣ (2 ^ K - 1) * 2 ^ (K + 8) := dvd_mul_right _ _
  have d : ∀ σ ∈ S4, Cg K (wd (act (Tab b e) σ)).D D := fun σ hσ => by
    have := gd_act (isTb_Tab b e) σ hσ
    change Cg K (gd (act (Tab b e) σ)) D
    rw [this]
    exact isRes_spec hD
  have a0 := wed2_spec hK hZ hM (d _ (by simp [S4])) h0
  have a1 := wed2_spec hK hZ hM (d _ (by simp [S4])) h1
  have a2 := wed2_spec hK hZ hM (d _ (by simp [S4])) h2
  have s := isRes_spec hs
  have t : Cg K (sumA (rep3.map fun g => wAll l (act (Tab b e) g))) ((r0 + (r1 + r2) : ℕ) : ℤ) := by
    push_cast
    refine a0.add (a1.add ?_)
    refine (cg_of_eq ?_).trans a2
    simp [sumA]
  have s' := s.add_right ((r0 + (r1 + r2) : ℕ) : ℤ)
  rw [sub_add_cancel] at s'
  refine t.trans (Int.ModEq.trans ?_ s'.symm)
  simp

/-- The polynomial in three variables, modulo `2 ^ K - 1`. -/
theorem f_cg {K N b Mx r0 r1 : ℕ} {l : List WB} {F : ℤ} (hK : Nat.ble 1 K = true) (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx)
    (h0 : isRes (2 ^ K - 1) (wed0 K (2 ^ K - 1) ((2 ^ K - 1) * 2 ^ (K + 8)) b Mx e19 (mk4 0 1 0 2) l) r0 = true)
    (h1 : isRes (2 ^ K - 1) (wed0 K (2 ^ K - 1) ((2 ^ K - 1) * 2 ^ (K + 8)) b Mx e19 (mk4 0 1 0 1) l) r1 = true)
    (hs : isRes (2 ^ K - 1) (F - ((4 * (N - 2) * r0 + 2 * r1 : ℕ) : ℤ)) 0 = true) : Cg K (ff N l (Tab b e19)) F := by
  have hK := Nat.le_of_ble_eq_true hK
  have hZ : (2 ^ K - 1) ∣ (2 ^ K - 1) * 2 ^ (K + 8) := dvd_mul_right _ _
  have a0 := wed0_spec hK hZ hM (gd_common (isTb_Tab b e19) _ (by simp)) h0
  have a1 := wed0_spec hK hZ hM (gd_common (isTb_Tab b e19) _ (by simp)) h1
  have s' := (isRes_spec hs).add_right ((4 * (N - 2) * r0 + 2 * r1 : ℕ) : ℤ)
  rw [sub_add_cancel] at s'
  have t : Cg K (ff N l (Tab b e19)) ((4 * (N - 2) * r0 + 2 * r1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    exact ((Rl_cg K).cst _).mul a0 |>.add (((Rl_cg K).cst _).mul a1)
  refine t.trans (Int.ModEq.trans ?_ s'.symm)
  simp

/-! ## All moduli -/

/-- The product of the moduli. -/
def prodM : List ℕ → ℕ
  | [] => 1
  | K :: l => (2 ^ K - 1) * prodM l

theorem prodM_eq : ∀ l : List ℕ, prodM l = (l.map fun K => 2 ^ K - 1).prod
  | [] => rfl
  | K :: l => by rw [prodM, prodM_eq l]; rfl

/-- `w + c n Q ^ d` is below the product. -/
def crtOk (w c Q : ℕ) (y : Bd) (Ks : List ℕ) : Bool :=
  match y with
  | ⟨n, d⟩ => Nat.blt (Nat.add w (Nat.mul c (Nat.mul n (Nat.pow Q d)))) (prodM Ks)

/-- Every number is coprime to the numbers that follow. -/
def copr : List ℕ → Bool
  | [] => true
  | K :: l => l.all (fun L => Nat.beq (Nat.gcd K L) 1) && copr l

theorem copr_spec : ∀ l, copr l = true → l.Pairwise Nat.Coprime
  | [], _ => List.Pairwise.nil
  | K :: l, h => by
    rw [copr, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨fun L hL => Nat.eq_of_beq_eq_true (h.1 L hL), copr_spec l h.2⟩

theorem crt {x W : ℤ} {c Q : ℕ} {y : Bd} {Ks : List ℕ} (hp : copr Ks = true) (h : ∀ K ∈ Ks, Cg K x W) (hx : |x| ≤ c * (y.n * (Q : ℤ) ^ y.d))
    (hb : crtOk W.natAbs c Q y Ks = true) : x = W := by
  refine eq_of_residues (copr_spec _ hp) h (n := W.natAbs + c * (y.n * Q ^ y.d)) ?_ ?_
  · refine (abs_sub _ _).trans ?_
    push_cast
    linarith
  · rw [← prodM_eq]
    exact Nat.le_of_ble_eq_true hb

theorem Tab_abs {b m : ℕ} {e : E6} {i j : Fin 4} (h : e.at i j ≤ m) : |Tab b e i j| ≤ (tbB i j).n * ((2 ^ (b * m) : ℕ) : ℤ) ^ (tbB i j).d := by
  unfold tbB Tab
  have p : (0 : ℤ) ≤ 2 ^ (b * e.at i j) := by positivity
  split_ifs with hij
  · subst hij
    rw [show e.at i i = 0 by fin_cases i <;> rfl, pt_zero]
    norm_num
  · rw [pt_eq, abs_of_nonneg p]
    push_cast
    rw [one_mul, pow_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b h)

/-- The exact sum over the three images with four points. -/
theorem w3_eq {b m Mx : ℕ} {e : E6} {l : List WB} {W : ℤ} {Ks : List ℕ} (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) (hp : copr Ks = true)
    (h : ∀ K ∈ Ks, Cg K (sumA (rep3.map fun g => wAll l (act (Tab b e) g))) W) (he : ∀ g ∈ rep3, ∀ i j, (e.perm g).at i j ≤ m)
    (hb : crtOk W.natAbs 3 (2 ^ (b * m)) (wAllT Mx l tbB) Ks = true) : sumA (rep3.map fun g => wAll l (act (Tab b e) g)) = W := by
  refine crt hp h ?_ hb
  have a : ∀ g ∈ rep3, |wAll l (act (Tab b e) g)| ≤ (wAllT Mx l tbB).n * ((2 ^ (b * m) : ℕ) : ℤ) ^ (wAllT Mx l tbB).d := fun g hg => by
    rw [← Tab_perm]
    exact (Rl_abs Nat.one_le_two_pow).wAllT (fun i j => Tab_abs (he g hg i j)) hM
  have a0 := a (mk4 0 1 2 3) (by simp [rep3])
  have a1 := a (mk4 0 2 1 3) (by simp [rep3])
  have a2 := a (mk4 0 3 1 2) (by simp [rep3])
  simp only [rep3, List.map_cons, List.map_nil, sumA]
  generalize wAllT Mx l tbB = y at a0 a1 a2 ⊢
  rw [Int.cast_id, add_zero]
  have a3 := abs_add_three (wAll l (act (Tab b e) (mk4 0 1 2 3))) (wAll l (act (Tab b e) (mk4 0 2 1 3))) (wAll l (act (Tab b e) (mk4 0 3 1 2)))
  rw [add_assoc] at a3
  refine a3.trans ?_
  rw [Nat.cast_ofNat]
  linarith

/-- The exact value of the polynomial in three variables at one point. -/
theorem f_eq {N b Mx : ℕ} {l : List WB} {F : ℤ} {Ks : List ℕ} (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) (hp : copr Ks = true)
    (h : ∀ K ∈ Ks, Cg K (ff N l (Tab b e19)) F) (hb : crtOk F.natAbs 1 (2 ^ (b * 361)) (ffT N Mx l tbB) Ks = true) : ff N l (Tab b e19) = F := by
  refine crt hp h ?_ hb
  have k : ∀ σ ∈ [mk4 0 1 0 2, mk4 0 1 0 1], ∀ i j, e19.at (σ i) (σ j) ≤ 361 := by decide +kernel
  have := (Rl_abs (Q := 2 ^ (b * 361)) Nat.one_le_two_pow).ffT (t := Tab b e19) (t' := tbB) (fun σ hσ i j => Tab_abs (k σ hσ i j)) N hM
  rw [Nat.cast_one, one_mul]
  exact this

/-! ## The bounds for the whole identity -/

theorem total_rel {A : Type} {B : Type} [CommRing A] [Add B] [Mul B] [Sub B] [IntCast B] {r : A → B → Prop} (h : Rl r) {t : Tb A} {t' : Tb B}
    (ht : ∀ i j, r (t i j) (t' i j)) {C : Cert} {Mx : ℕ} (hM : ∀ B ∈ C.wed, B.n + 2 * B.m ≤ Mx) : r (total C t) (totalT Mx C t') := by
  unfold total totalT
  rw [sum_wedP]
  exact h.sub (h.sub (h.sub (h.sub (h.sub (h.sub (h.pev (ht _ _) _) (h.cst _)) (h.sum _ fun P _ => h.pairP ht C.N P))
    (h.sum _ fun P _ => h.levP ht C.N P)) (h.sum _ fun P _ => h.sqP ht P)) (h.mul (h.gd ht) (h.sum _ fun P _ => h.sqP ht P)))
    (h.add (h.mul (h.cst _) (h.wAllT ht hM)) (h.ffT (fun _ _ _ _ => ht _ _) C.N hM))

open MvPolynomial in
theorem resid_boundT {C : Cert} {Mx : ℕ} (hM : ∀ B ∈ C.wed, B.n + 2 * B.m ≤ Mx) :
    nrm (resid C) ≤ 24 * (totalT Mx C tbB).n ∧ (resid C).totalDegree ≤ (totalT Mx C tbB).d := by
  have h1 : ∀ σ ∈ S4, nrm (total C (act Xt σ)) ≤ (totalT Mx C tbB).n ∧ (total C (act Xt σ)).totalDegree ≤ (totalT Mx C tbB).d := by
    intro σ hσ
    refine total_rel Rl_bd (t := act Xt σ) (t' := tbB) (fun i j => ?_) hM
    unfold act Xt tbB
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij])]
      have : (1 : P6) = MvPolynomial.C 1 := rfl
      exact ⟨by rw [this]; exact (nrm_C 1).trans (by norm_num), by rw [this, totalDegree_C]⟩
    · rw [if_neg hij, if_neg fun h => hij (S4_injective σ hσ h)]
      exact ⟨(nrm_monomial _ _).trans (by norm_num), by rw [totalDegree_X]⟩
  generalize totalT Mx C tbB = y at h1 ⊢
  have h2 : ∀ l : List (Fin 4 → Fin 4), (∀ σ ∈ l, σ ∈ S4) → nrm (sumA (l.map fun σ => total C (act Xt σ))) ≤ l.length * y.n ∧
      (sumA (l.map fun σ => total C (act Xt σ))).totalDegree ≤ y.d := by
    intro l
    induction l with
    | nil => simp [sumA, nrm]
    | cons σ l ih =>
      intro hl
      have i1 := ih fun τ hτ => hl τ (by simp [hτ])
      have i2 := h1 σ (hl σ (by simp))
      simp only [List.map_cons, sumA]
      refine ⟨(nrm_add _ _).trans ?_, (totalDegree_add _ _).trans (max_le i2.2 i1.2)⟩
      rw [List.length_cons]
      push_cast
      linarith [i1.1, i2.1]
  exact h2 S4 fun _ h => h

/-! ## Sums in pieces -/

theorem sumA_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) : ∀ l : List α, sumA ((l.flatMap g).map f) = sumA (l.map fun a => sumA ((g a).map f))
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.map_append, sumA_append, sumA_flatMap f g l]; rfl

/-- All pairs of a block and an image. -/
def pairImg (l : List PB) : List (PB × (Fin 4 → Fin 4)) := l.flatMap fun B => rep6.map fun g => (B, g)
def sqImg (l : List SB) : List (SB × (Fin 4 → Fin 4)) := l.flatMap fun B => (reps B.grp).map fun g => (B, g)

/-- The value for a block and an image. -/
def pairV (N b : ℕ) (e : E6) (x : PB × (Fin 4 → Fin 4)) : ℤ := pairF N b x.1 (e.perm x.2)
def sqV (b : ℕ) (e : E6) (x : SB × (Fin 4 → Fin 4)) : ℤ := (((grp x.1.grp).length : ℕ) : ℤ) * sqF b e x.1 x.2

theorem pairs_img (N b : ℕ) (e : E6) (l : List PB) : sumA (l.map (pairS N b e)) = sumA ((pairImg l).map (pairV N b e)) := by
  rw [pairImg, sumA_flatMap]
  exact congrArg sumA (List.map_congr_left fun B _ => by rw [List.map_map]; rfl)

theorem sqs_img (b : ℕ) (e : E6) (l : List SB) : sumA (l.map (sqS b e)) = sumA ((sqImg l).map (sqV b e)) := by
  rw [sqImg, sumA_flatMap]
  refine congrArg sumA (List.map_congr_left fun B _ => ?_)
  rw [List.map_map, sqS, mul_sumA]
  rfl

/-! ## The bound for the coefficients -/

/-- **All coefficients of the difference of the two sides are tiny**, from the exact values of the parts. -/
theorem small_of {C : Cert} {Mx D r h A b δ k n : ℕ} {e : E6} {Lo : List Ln} {L : List (List (List ℤ))} {x z u W Y : ℤ}
    (hlev : C.lev = []) (hwed : ∀ B ∈ C.wed, B.ok = true) (hM : ∀ B ∈ C.wed, B.n + 2 * B.m ≤ Mx) (hok : orderOk D r h e Lo A = true) (hb : 1 ≤ b)
    (hbd : (Nat.ble (totalT Mx C tbB).d D && Nat.ble (24 * (totalT Mx C tbB).n) n) = true) (hn : n + δ < 2 ^ b)
    (hx : sumA (C.pair.map (pairS C.N b e)) = x) (hz : sumA (C.sq.map (sqS b e)) = z) (hu : sumA (C.dsq.map (sqS b e)) = u)
    (hW : sumA (rep3.map fun g => wAll C.wed (act (Tab b e) g)) = W)
    (hf : ∀ t : Tb ℤ, IsTb t → ff C.N C.wed t = p3 L (t 0 1) (t 0 2) (t 1 2)) (hY : sumA (S4.map (p3E L b e)) = Y)
    (hdig : digI b δ k (tgtS b e C.tgt - 24 * C.lam - x - z - gd (Tab b e) * u - (((C.N - 3) * (C.N - 2) : ℕ) * (8 * W) + Y)) = true) :
    nrm (resid C) ≤ A * δ := by
  rw [Bool.and_eq_true] at hbd
  have h1 := resid_boundT hM
  have h3 : symm (total C) (Kt b e) = tgtS b e C.tgt - 24 * C.lam - x - z - gd (Tab b e) * u - (((C.N - 3) * (C.N - 2) : ℕ) * (8 * W) + Y) := by
    have h5 : sumA (C.wed.map (wedS C.N b e)) = ((C.N - 3) * (C.N - 2) : ℕ) * (8 * W) + Y := by
      change sumA (C.wed.map fun B => symm (wedP C.N B) (Tab b e)) = _
      rw [symm_wedP C.N hwed (isTb_Tab b e), symm_ff hf, hY, ← sumA_eq, hW]
    have h2 : sumA (C.lev.map (levS C.N b e)) = 0 := by rw [hlev]; rfl
    rw [← value_eq b e C (by rw [hlev]; simp), value_split hx h2 hz hu h5, sub_zero]
  refine resid_small' hok hb (h1.2.trans (Nat.le_of_ble_eq_true hbd.1)) (h1.1.trans ?_) hn (by rw [h3]; exact hdig)
  exact_mod_cast Nat.le_of_ble_eq_true hbd.2

end HE.FP
