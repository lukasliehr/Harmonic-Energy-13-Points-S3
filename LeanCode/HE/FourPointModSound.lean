module

public import HE.FourPointMod
public import HE.FourPointEval
public import HE.WedgeFast
public import Mathlib.Data.Int.ModEq

/-!
# The evaluation modulo `2 ^ K - 1` is correct

`wed0_spec`, `wed2_spec`: the kernel's value of the wedge blocks at one image is congruent to the value of the blocks. `eq_of_residues`: two
integers below the product of the moduli that are congruent for all moduli are equal.
-/

@[expose] public section

namespace HE.FP

/-- Congruence modulo `2 ^ K - 1`. -/
abbrev Cg (K : ℕ) (x y : ℤ) : Prop := x ≡ y [ZMOD ((2 ^ K - 1 : ℕ) : ℤ)]

theorem Rl_cg (K : ℕ) : Rl (Cg K) where
  add h₁ h₂ := h₁.add h₂
  sub h₁ h₂ := h₁.sub h₂
  mul h₁ h₂ := h₁.mul h₂
  cst _ := Int.ModEq.refl _

variable {K : ℕ}

theorem cg_of_eq {x y : ℤ} (h : x = y) : Cg K x y := by rw [h]

theorem cg_pow : Cg K (2 ^ K) 1 := by
  refine (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

theorem fo_spec (n : ℕ) : Cg K (fo K (2 ^ K - 1) n : ℕ) n := by
  have h : fo K (2 ^ K - 1) n = n % 2 ^ K + n / 2 ^ K := by
    change (n &&& (2 ^ K - 1)) + (n >>> K) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e : ((n : ℕ) : ℤ) = (n % 2 ^ K : ℕ) + 2 ^ K * (n / 2 ^ K : ℕ) := by
    conv_lhs => rw [← Nat.mod_add_div n (2 ^ K)]
    push_cast
    ring
  rw [h, e]
  push_cast
  refine (Int.ModEq.refl _).add ?_
  simpa using (cg_pow (K := K)).symm.mul_right ((n : ℤ) / 2 ^ K)

theorem rd_spec (x : ℤ) : Cg K (rd K (2 ^ K - 1) x) x := by
  cases x with
  | ofNat n => exact fo_spec n
  | negSucc n =>
    change Cg K (Int.negOfNat (fo K (2 ^ K - 1) (n + 1))) _
    rw [Int.negOfNat_eq, Int.negSucc_eq]
    have := (fo_spec (K := K) (n + 1)).neg
    push_cast at this ⊢
    exact this

theorem cg_pow_mod (x : ℕ) : Cg K (2 ^ (x % K)) (2 ^ x) := by
  conv_rhs => rw [← Nat.mod_add_div x K, pow_add, pow_mul]
  have h := ((Int.ModEq.refl (2 ^ (x % K) : ℤ)).mul ((cg_pow (K := K)).pow (x / K))).symm
  rw [one_pow, mul_one] at h
  exact h

theorem pm_spec (b e : ℕ) : Cg K (pm K b e) (pt b e) := by
  rw [pt_eq]
  change Cg K ((2 ^ (b * e % K) : ℕ) : ℤ) _
  push_cast
  exact cg_pow_mod _

theorem sb_spec (hK : 1 ≤ K) {Z : ℕ} (hZ : (2 ^ K - 1) ∣ Z) (p n : ℕ) : Cg K (sb K (2 ^ K - 1) Z p n : ℕ) (p - n) := by
  have h1 : 1 ≤ 2 ^ K - 1 := by
    have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  unfold sb
  split
  · rename_i h
    refine (fo_spec _).trans ?_
    change Cg K ((p + (Z - n) : ℕ) : ℤ) _
    rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_ble_eq_true h)]
    refine (Int.modEq_iff_dvd.2 ?_)
    obtain ⟨c, rfl⟩ := hZ
    exact ⟨-c, by push_cast; ring⟩
  · refine (fo_spec _).trans ?_
    change Cg K ((p + n * (2 ^ K - 1 - 1) : ℕ) : ℤ) _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1]
    exact (Int.modEq_iff_dvd.2 ⟨-n, by push_cast; ring⟩)

/-! ## The table -/

/-- The numbers of the recursion as integers. -/
def Xp.wd (X : Xp) (D : ℤ) : Wd ℤ where
  l0 := 2 ^ X.l0
  l1 := 2 ^ X.l1
  l2 := 2 ^ X.l2
  l3 := 2 ^ X.l3
  S := 2 ^ X.s
  T := 2 ^ X.t
  F := 2 ^ X.v + 2 ^ X.st - 2 ^ X.u
  G := 2 ^ X.u + 2 ^ X.st - 2 ^ X.v
  D := D

theorem sr_st0 (hK : 1 ≤ K) {Z : ℕ} (hZ : (2 ^ K - 1) ∣ Z) {w : Wd ℤ} {X : Xp} {D : ℤ} (H : Rl.WR (Cg K) w (X.wd D)) (hD : w.D = 0) :
    SR (fun p (q : ℕ) => Cg K p.1 q) w 0 1 (st0 K (2 ^ K - 1) Z X) := by
  have S := (Rl_cg K).sr0 H hD
  refine ⟨S.z, S.o, ?_⟩
  intro p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12'
    h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12
  refine (S.st h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12).trans (((sb_spec hK hZ _ _).trans ?_).symm)
  refine cg_of_eq ?_
  change ((2 * ((p0' <<< X.l0 + p1' <<< X.l1) + (p2' <<< X.l2 + p3' <<< X.l3) + (q03' <<< X.u + q12' <<< X.v)) : ℕ) : ℤ)
    - (((q00' + q11') + (q22' + q33') + 2 * (((q01' + q23') <<< X.t + (q02' + q13') <<< X.s + (q03' + q12') <<< X.st)
      + (q03' <<< X.v + q12' <<< X.u)) : ℕ) : ℤ) = _
  simp only [Nat.shiftLeft_eq, wst0, Xp.wd]
  push_cast
  ring

theorem sr_st2 (hK : 1 ≤ K) {Z : ℕ} (hZ : (2 ^ K - 1) ∣ Z) {w : Wd ℤ} {X : Xp} {D : ℕ} (H : Rl.WR (Cg K) w (X.wd D)) :
    SR (fun p (q : ℕ × ℕ) => Rl.PR (Cg K) p ((q.1 : ℤ), (q.2 : ℤ))) w (0, 0) (1, 0) (st2 K (2 ^ K - 1) Z X D) := by
  have S := (Rl_cg K).sr H
  refine ⟨S.z, S.o, ?_⟩
  intro p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12'
    h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12
  have h := S.st h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12
  constructor
  · refine h.1.trans (((sb_spec hK hZ _ _).trans ?_).symm)
    refine cg_of_eq ?_
    change ((2 * (((p0'.1 <<< X.l0 + p1'.1 <<< X.l1) + (p2'.1 <<< X.l2 + p3'.1 <<< X.l3) + (q03'.1 <<< X.u + q12'.1 <<< X.v)) + D * q12'.2) : ℕ) : ℤ)
      - (((q00'.1 + q11'.1) + (q22'.1 + q33'.1) + 2 * ((((q01'.1 + q23'.1) <<< X.t + (q02'.1 + q13'.1) <<< X.s + (q03'.1 + q12'.1) <<< X.st)
        + (q03'.1 <<< X.v + q12'.1 <<< X.u)) + D * q03'.2) : ℕ) : ℤ) = _
    simp only [Nat.shiftLeft_eq, wst, Xp.wd]
    push_cast
    ring
  · refine h.2.trans (((sb_spec hK hZ _ _).trans ?_).symm)
    refine cg_of_eq ?_
    change ((2 * (((p0'.2 <<< X.l0 + p1'.2 <<< X.l1) + (p2'.2 <<< X.l2 + p3'.2 <<< X.l3) + (q03'.2 <<< X.u + q12'.2 <<< X.v)) + q12'.1) : ℕ) : ℤ)
      - (((q00'.2 + q11'.2) + (q22'.2 + q33'.2) + 2 * ((((q01'.2 + q23'.2) <<< X.t + (q02'.2 + q13'.2) <<< X.s + (q03'.2 + q12'.2) <<< X.st)
        + (q03'.2 <<< X.v + q12'.2 <<< X.u)) + q03'.1) : ℕ) : ℤ) = _
    simp only [Nat.shiftLeft_eq, wst, Xp.wd]
    push_cast
    ring

theorem wr_xps (b : ℕ) (e : E6) (σ : Fin 4 → Fin 4) {D : ℤ} (hD : Cg K (wd (act (Tab b e) σ)).D D) :
    Rl.WR (Cg K) (wd (act (Tab b e) σ)) ((xps K b e σ).wd D) := by
  have h1 : ∀ x, Cg K (pt b x) (2 ^ xp K b x) := fun x => by
    have := (pm_spec (K := K) b x).symm
    refine this.trans (cg_of_eq ?_)
    change ((2 ^ (b * x % K) : ℕ) : ℤ) = _
    push_cast
    rfl
  have h2 : ∀ x y, Cg K (pt b x * pt b y) (2 ^ xp K b (x + y)) := fun x y => by
    refine Int.ModEq.trans (cg_of_eq ?_) (h1 (x + y))
    rw [pt_eq, pt_eq, pt_eq, ← pow_add, mul_add]
  exact ⟨h1 _, h1 _, h1 _, h1 _, h1 _, h1 _, ((h2 _ _).add (h2 _ _)).sub (h2 _ _), ((h2 _ _).add (h2 _ _)).sub (h2 _ _), hD⟩

/-! ## The blocks -/

theorem kvM_spec {P : Type} {z : P} {pr : P → ℕ} {L : Lv P} {M : ℕ} {t : Tb ℤ}
    (h : ∀ i j l, Cg K (E 0 M (wV (wd t) M).1 i j l).1 (pr (g3 z L i j l))) : ∀ (T : List Tm) (p n : ℕ),
    Cg K (kvM z pr L T p n) (p - n + kv M T t)
  | [], p, n => by rw [kvM, kv_eq, tv_nil, Int.subNatNat_eq_coe, add_zero]
  | (.ofNat c, i, j, l) :: T, p, n => by
    rw [kvM, kv_eq, tv_cons, ← kv_eq]
    refine (kvM_spec h T _ _).trans ?_
    change Cg K (((p + c * pr (g3 z L i j l) : ℕ) : ℤ) - n + kv M T t) (p - n + ((c : ℤ) * _ + kv M T t))
    push_cast
    have := ((Int.ModEq.refl (c : ℤ)).mul (h i j l)).symm
    have e : ∀ x y : ℤ, (p : ℤ) + x - n + y = p - n + (x + y) := fun x y => by ring
    rw [e]
    exact (Int.ModEq.refl _).add (this.add (Int.ModEq.refl _))
  | (.negSucc c, i, j, l) :: T, p, n => by
    rw [kvM, kv_eq, tv_cons, ← kv_eq]
    refine (kvM_spec h T _ _).trans ?_
    change Cg K ((p : ℤ) - ((n + (c + 1) * pr (g3 z L i j l) : ℕ) : ℤ) + kv M T t) (p - n + ((Int.negSucc c : ℤ) * _ + kv M T t))
    rw [Int.negSucc_eq]
    push_cast
    have := ((Int.ModEq.refl (-((c : ℤ) + 1))).mul (h i j l)).symm
    have e : ∀ x y : ℤ, (p : ℤ) - (n + (c + 1) * x) + y = p - n + (-((c : ℤ) + 1) * x + y) := fun x y => by ring
    rw [e]
    exact (Int.ModEq.refl _).add (this.add (Int.ModEq.refl _))

theorem polyM_eq (b w top e : ℕ) (c : List ℕ) :
    polyM K b w top e c = c.map (lcd w (ofs w) ((List.range top).map fun k => pm K b (Nat.mul e k))) :=
  List.map_congr_left fun _ _ => dot_sub _ _ _

theorem poly_spec (b w top e P : ℕ) :
    Cg K (lcd w (ofs w) ((List.range top).map fun k => pm K b (Nat.mul e k)) P) (lcd w (ofs w) ((List.range top).map (pw (pt b e))) P) := by
  refine (Rl_cg K).lcd (fun k => ?_) _ _ _ _
  refine (pm_spec b (Nat.mul e k)).trans (cg_of_eq ?_)
  change pt b (e * k) = _
  rw [pw_eq, pt_eq, pt_eq, ← pow_mul, mul_assoc]

theorem wedM_spec {P : Type} {z : P} {pr : P → ℕ} {V : List (Lv P)} {t : Tb ℤ} {b s r : ℕ} (hs : t 0 1 = pt b s) (hr : t 2 3 = pt b r)
    (l : List WB) (h : ∀ B ∈ l, ∀ i j k, Cg K (E 0 (B.n + 2 * B.m) (wV (wd t) (B.n + 2 * B.m)).1 i j k).1
      (pr (g3 z (V.getD (B.n + 2 * B.m) []) i j k))) : Cg K (wedM K (2 ^ K - 1) z pr V b s r l) (wAll l t) := by
  unfold wedM wAll
  refine (rd_spec _).trans ((Rl_cg K).sum l fun B hB => (rd_spec _).trans ?_)
  unfold wedQ
  refine (Rl_cg K).sum _ fun c _ => ?_
  rw [polyM_eq, polyM_eq, hs, hr]
  refine (Rl_cg K).ip_map _ _ (fun P => poly_spec _ _ _ _ _) fun row => (rd_spec _).trans ?_
  refine (Rl_cg K).ip_map _ _ (fun T => ?_) (fun P => poly_spec _ _ _ _ _)
  have := kvM_spec (h B hB) T 0 0
  simpa using this

theorem isRes_spec {x : ℤ} {r : ℕ} (h : isRes (2 ^ K - 1) x r = true) : Cg K x r := by
  cases x with
  | ofNat n =>
    have h1 : n % (2 ^ K - 1) = r := Nat.eq_of_beq_eq_true h
    rw [← h1]
    exact Int.natCast_modEq_iff.2 (Nat.mod_modEq _ _).symm
  | negSucc n =>
    have h1 : (n + 1 + r) % (2 ^ K - 1) = 0 := Nat.eq_of_beq_eq_true h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
    refine Int.modEq_iff_dvd.2 ⟨c, ?_⟩
    rw [Int.negSucc_eq]
    have : ((n + 1 + r : ℕ) : ℤ) = ((2 ^ K - 1) * c : ℕ) := by rw [hc]
    rw [Nat.cast_mul] at this
    rw [← this]
    push_cast
    ring

/-- The wedge blocks at an image with a common point. -/
theorem wed0_spec (hK : 1 ≤ K) {Z b Mx r : ℕ} {e : E6} {σ : Fin 4 → Fin 4} {l : List WB} (hZ : (2 ^ K - 1) ∣ Z)
    (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) (hD : (wd (act (Tab b e) σ)).D = 0) (h : isRes (2 ^ K - 1) (wed0 K (2 ^ K - 1) Z b Mx e σ l) r = true) :
    Cg K (wAll l (act (Tab b e) σ)) r := by
  refine Int.ModEq.trans (Int.ModEq.symm ?_) (isRes_spec h)
  refine wedM_spec rfl rfl l fun B hB i j k => ?_
  exact g3_spec (sr_st0 hK hZ (wr_xps b e σ (D := 0) (by rw [hD])) hD) (hM B hB) i j k

/-- The wedge blocks at an image with four points. -/
theorem wed2_spec (hK : 1 ≤ K) {Z b Mx r D : ℕ} {e : E6} {σ : Fin 4 → Fin 4} {l : List WB} (hZ : (2 ^ K - 1) ∣ Z)
    (hM : ∀ B ∈ l, B.n + 2 * B.m ≤ Mx) (hD : Cg K (wd (act (Tab b e) σ)).D D)
    (h : isRes (2 ^ K - 1) (wed2 K (2 ^ K - 1) Z b Mx D e σ l) r = true) : Cg K (wAll l (act (Tab b e) σ)) r := by
  refine Int.ModEq.trans (Int.ModEq.symm ?_) (isRes_spec h)
  refine wedM_spec rfl rfl l fun B hB i j k => ?_
  exact (g3_spec (sr_st2 hK hZ (wr_xps b e σ hD)) (hM B hB) i j k).1

/-! ## The Chinese remainder theorem -/

theorem coprime_moduli {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime (2 ^ a - 1) (2 ^ b - 1) := by
  rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, h]
  rfl

theorem dvd_prod (x : ℤ) : ∀ Ks : List ℕ, Ks.Pairwise Nat.Coprime → (∀ K ∈ Ks, ((2 ^ K - 1 : ℕ) : ℤ) ∣ x) →
    (((Ks.map fun K => 2 ^ K - 1).prod : ℕ) : ℤ) ∣ x
  | [], _, _ => by simp
  | K :: Ks, hp, h => by
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.prod_cons, Nat.cast_mul]
    refine IsCoprime.mul_dvd ?_ (h K (by simp)) (dvd_prod x Ks hp.2 fun L hL => h L (by simp [hL]))
    refine Nat.isCoprime_iff_coprime.2 (Nat.coprime_list_prod_right_iff.2 fun n hn => ?_)
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hn
    exact coprime_moduli (hp.1 L hL)

/-- Two integers that are congruent for all moduli are equal if their difference is small. -/
theorem eq_of_residues {x y : ℤ} {Ks : List ℕ} (hp : Ks.Pairwise Nat.Coprime) (h : ∀ K ∈ Ks, Cg K x y) {n : ℕ} (hn : |y - x| ≤ n)
    (hb : n < (Ks.map fun K => 2 ^ K - 1).prod) : x = y := by
  have h1 := dvd_prod (y - x) Ks hp fun K hK => (Int.modEq_iff_dvd.1 (h K hK))
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (lt_of_le_of_lt hn (by exact_mod_cast hb))
  linarith

end HE.FP
