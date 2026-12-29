module

public import HE.FourPointSteps
public import HE.FourPointSlots

/-!
# The order of the monomials: the check in parts is correct

`orderOk_of`: if all parts of the list pass the check, then the list passes `orderOk`.
-/

@[expose] public section

namespace HE.FP

/-! ## The slots of the images -/

theorem packW_dot (m e : E6) (E : List E6) : m.dot (packW (e :: E)) = m.dot e + 65536 * m.dot (packW E) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := m
  rw [packW]
  generalize packW E = W
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := W
  change a0 * (e.x0 + 65536 * b0) + (a1 * (e.x1 + 65536 * b1) + (a2 * (e.x2 + 65536 * b2) + (a3 * (e.x3 + 65536 * b3)
    + (a4 * (e.x4 + 65536 * b4) + a5 * (e.x5 + 65536 * b5))))) = (a0 * e.x0 + (a1 * e.x1 + (a2 * e.x2 + (a3 * e.x3 + (a4 * e.x4 + a5 * e.x5)))))
      + 65536 * (a0 * b0 + (a1 * b1 + (a2 * b2 + (a3 * b3 + (a4 * b4 + a5 * b5)))))
  ring

theorem scan_eq (h : ℕ) (m : E6) : ∀ (E : List E6) (u o : ℕ), (∀ e ∈ E, m.dot e < 65536) →
    scan h E.length (m.dot (packW E)) u o = (bits m E u, orb h m E o)
  | [], _, _, _ => rfl
  | e :: E, u, o, hE => by
    have h1 : Nat.mod (m.dot (packW (e :: E))) 65536 = m.dot e := by
      have := hE e (by simp)
      change m.dot (packW (e :: E)) % 65536 = _
      rw [packW_dot]; omega
    have h2 : Nat.shiftRight (m.dot (packW (e :: E))) 16 = m.dot (packW E) := by
      have := hE e (by simp)
      change m.dot (packW (e :: E)) >>> 16 = _
      rw [packW_dot, Nat.shiftRight_eq_div_pow]; omega
    rw [List.length_cons, scan, h1, h2, scan_eq h m E _ _ fun e' he => hE e' (by simp [he])]
    rfl

theorem dot_lt {m e : E6} {D M : ℕ} (hm : Nat.ble m.deg D = true) (he : wts M e = true) (hM : D * M < 65536) : m.dot e < 65536 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := m
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := e
  have h1 : a0 + (a1 + (a2 + (a3 + (a4 + a5)))) ≤ D := Nat.le_of_ble_eq_true hm
  simp only [wts, Bool.and_eq_true] at he
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := he
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 := Nat.le_of_ble_eq_true h3
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 := Nat.le_of_ble_eq_true h5
  replace h6 := Nat.le_of_ble_eq_true h6
  replace h7 := Nat.le_of_ble_eq_true h7
  refine lt_of_le_of_lt ?_ hM
  calc a0 * b0 + (a1 * b1 + (a2 * b2 + (a3 * b3 + (a4 * b4 + a5 * b5))))
      ≤ a0 * M + (a1 * M + (a2 * M + (a3 * M + (a4 * M + a5 * M)))) := by gcongr
    _ = (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) * M := by ring
    _ ≤ D * M := Nat.mul_le_mul_right _ h1

/-! ## The lines -/

theorem digit_orb {h w : ℕ} {E : List E6} (hE : E.length < 2 ^ h) (m : E6) :
    Nat.mod (Nat.shiftRight (orb h m E 0) (Nat.mul h w)) (Nat.pow 2 h) = mult E m w := by
  change orb h m E 0 >>> (h * w) % 2 ^ h = _
  rw [orb_eq, zero_add, Nat.shiftRight_eq_div_pow, pow_mul, digit_psum]
  · simp [coef, mult, Function.comp_def]
  · simpa [Function.comp_def] using hE

theorem psum_cons (h : ℕ) (E : List E6) (l : Ln) (L : List Ln) :
    psum (2 ^ h) (terms E (l :: L)) = l.a * orb h l.m E 0 + psum (2 ^ h) (terms E L) := by
  have : terms E (l :: L) = (E.map fun e => (l.a, l.m.dot e)) ++ terms E L := by simp [terms]
  rw [orb_eq, zero_add, this]
  simp only [psum, List.map_append, List.sum_append, List.map_map, Function.comp_def, one_mul]
  rw [List.sum_map_mul_left]

/-- What `run3` proves. -/
theorem run3_spec {h T D M : ℕ} {E : List E6} (hl : E.length = 24) (hE : 24 < 2 ^ h) (hw : ∀ e ∈ E, wts M e = true) (hM : D * M < 65536) :
    ∀ (L : List Ln) (u s u' s' : ℕ), degs D L = true → run3 h T (packW E) L u s = some (u', s') →
      (run1 E L u).isSome ∧ s' = s + psum (2 ^ h) (terms E L) ∧
        ∀ l ∈ L, 24 + T / (2 ^ h) ^ l.w % 2 ^ h ≤ 2 * (l.a * mult E l.m l.w)
  | [], u, s, u', s', _, e => by
    injection e with e; injection e with e1 e2; subst e1; subst e2
    simp [run1, psum, terms]
  | l :: L, u, s, u', s', hd, e => by
    rw [degs, Bool.and_eq_true] at hd
    have hs : scan h 24 (l.m.dot (packW E)) u 0 = (bits l.m E u, orb h l.m E 0) := by
      rw [← hl]; exact scan_eq h l.m E u 0 fun e he => dot_lt hd.1 (hw e he) hM
    rw [run3] at e
    rw [hs] at e
    dsimp only at e
    cases h1 : Nat.testBit u l.w with
    | true => rw [h1] at e; cases e
    | false =>
      rw [h1, cond_false, digit_orb (by omega)] at e
      cases h2 : Nat.ble (Nat.add 24 (Nat.mod (Nat.shiftRight T (Nat.mul h l.w)) (Nat.pow 2 h))) (Nat.mul 2 (Nat.mul l.a (mult E l.m l.w))) with
      | false => rw [h2] at e; cases e
      | true =>
        rw [h2, cond_true] at e
        obtain ⟨i1, i2, i3⟩ := run3_spec hl hE hw hM L _ _ _ _ hd.2 e
        refine ⟨?_, ?_, ?_⟩
        · rw [run1, h1, cond_false]; exact i1
        · rw [i2, psum_cons]
          change s + l.a * orb h l.m E 0 + _ = _
          ring
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · have := Nat.le_of_ble_eq_true h2
            change 24 + T >>> (h * l'.w) % 2 ^ h ≤ 2 * (l'.a * mult E l'.m l'.w) at this
            rwa [Nat.shiftRight_eq_div_pow, pow_mul] at this
          · exact i3 l' hl'

/-- The step of `run2`, forwards. -/
theorem run2_step (h : ℕ) (E : List E6) (l : Ln) (L : List Ln) (done : List Ln)
    (hs : E.length * ((done.map fun l => l.a).sum) < 2 ^ h) (hE : E.length < 2 ^ h)
    (h1 : 24 + (done.map fun l' => l'.a * mult E l'.m l.w).sum ≤ l.a * mult E l.m l.w)
    (h2 : (run2 h E L (psum (2 ^ h) (terms E (l :: done)))).isSome) : (run2 h E (l :: L) (psum (2 ^ h) (terms E done))).isSome := by
  have e1 : Nat.mod (Nat.shiftRight (psum (2 ^ h) (terms E done)) (Nat.mul h l.w)) (Nat.pow 2 h)
      = (done.map fun l' => l'.a * mult E l'.m l.w).sum := by
    change psum (2 ^ h) (terms E done) >>> (h * l.w) % 2 ^ h = _
    rw [Nat.shiftRight_eq_div_pow, pow_mul, digit_psum _ _ _ (by rw [sum_terms]; exact hs), coef_terms]
  have e3 : Nat.add (psum (2 ^ h) (terms E done)) (Nat.mul l.a (orb h l.m E 0)) = psum (2 ^ h) (terms E (l :: done)) := by
    rw [psum_cons, add_comm]; rfl
  rw [run2, e1, digit_orb hE, e3, show Nat.ble (Nat.add 24 (done.map fun l' => l'.a * mult E l'.m l.w).sum) (Nat.mul l.a (mult E l.m l.w)) = true
    from Nat.ble_eq_true_of_le h1, cond_true]
  exact h2

theorem run2_of {h : ℕ} {E : List E6} (hE : E.length < 2 ^ h) : ∀ (T done : List Ln),
    T.Pairwise (fun l l' => ∀ e ∈ E, l'.m.dot e ≠ l.w) → E.length * ((T.map fun l => l.a).sum + (done.map fun l => l.a).sum) < 2 ^ h →
    (∀ l ∈ T, 24 + ((T.map fun l' => l'.a * mult E l'.m l.w).sum + (done.map fun l' => l'.a * mult E l'.m l.w).sum) ≤ 2 * (l.a * mult E l.m l.w)) →
    (run2 h E T (psum (2 ^ h) (terms E done))).isSome
  | [], _, _, _, _ => by simp [run2]
  | l :: T, done, hp, hs, hi => by
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.sum_cons] at hs
    have h0 : (T.map fun l' => l'.a * mult E l'.m l.w).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hx
      have : mult E l'.m l.w = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
        exact if_neg (hp.1 l' hl' e' he')
      rw [this, mul_zero]
    refine run2_step h E l T done (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hs) hE ?_ ?_
    · have := hi l (by simp)
      rw [List.map_cons, List.sum_cons, h0] at this
      omega
    · refine run2_of hE T (l :: done) hp.2 (by rw [List.map_cons, List.sum_cons]; convert hs using 2; ring) fun l' hl' => ?_
      have := hi l' (by simp [hl'])
      simp only [List.map_cons, List.sum_cons] at this ⊢
      omega

theorem cover_of {D r u : ℕ} (h : ∀ a ≤ D, coverAt D r u a = true) : cover D r u = true := (allLe_iff _ D).2 h

theorem coverFrom_spec {D r u a : ℕ} : ∀ {n : ℕ}, coverFrom D r u a n = true → ∀ i, a ≤ i → i < a + n → coverAt D r u i = true
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    rw [coverFrom, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i (a + n) with h3 | h3
    · exact coverFrom_spec h.2 i h1 h3
    · rw [show i = a + n by omega]; exact h.1

/-- **The check in parts.** -/
theorem orderOk_of {D r h A T M u v : ℕ} {e : E6} {L : List Ln} (hp : Part h T (packW (imgs e)) r D L 0 0 0 0 u T v A)
    (hh : 24 * A < 2 ^ h) (h24 : 24 < 2 ^ h) (hw : ((imgs e).all fun x => wts M x) = true) (hM : D * M < 65536) (hc : cover D r v = true) :
    orderOk D r h e L A = true := by
  have hl : (imgs e).length = 24 := by rw [imgs, List.length_map, S4_length]
  obtain ⟨h1, h2, h3⟩ := run3_spec hl h24 (List.all_eq_true.1 hw) hM L 0 0 u T hp.deg hp.run
  rw [zero_add] at h2
  have hA : (L.map fun l => l.a).sum = A := by rw [← hp.sum, suma_eq, zero_add]
  have h4 : (run2 h (imgs e) L.reverse 0).isSome := by
    have := run2_of (E := imgs e) (h := h) (by rw [hl]; exact h24) L.reverse [] (by
      rw [List.pairwise_reverse]
      exact (run1_spec _ L 0 h1).1) (by simpa [List.map_reverse, List.sum_reverse, hA, hl] using hh) fun l hl' => by
        rw [List.mem_reverse] at hl'
        have := h3 l hl'
        rw [h2, digit_psum _ _ _ (by rw [sum_terms, hl, hA]; exact hh), coef_terms] at this
        simpa [List.map_reverse, List.sum_reverse] using this
    simpa [psum, terms] using this
  unfold orderOk
  rw [h1, h4, hp.sum, hp.codes]
  simp [hc, hh, Nat.blt_eq]

end HE.FP
