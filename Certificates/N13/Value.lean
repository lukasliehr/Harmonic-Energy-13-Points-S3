module

public import HE.Ord18.Main
public import N13.Checks
public import N13.ChecksW
public import N13.ChecksF
public import N13.ChecksL
public import N13.ChecksB
public import N13.W3
public import N13.F3
public import N13.W00
public import N13.W01a
public import N13.W01b
public import N13.W02a
public import N13.W02b
public import N13.W03a
public import N13.W03b
public import N13.W04a
public import N13.W04b
public import N13.W05
public import N13.W06a
public import N13.W06b
public import N13.W07a
public import N13.W07b
public import N13.W08
public import N13.W09a
public import N13.W09b
public import N13.W10a
public import N13.W10b
public import N13.W11a
public import N13.W11b
public import N13.W12a
public import N13.W12b
public import N13.W13
public import N13.W14a
public import N13.W14b
public import N13.W15a
public import N13.W15b
public import N13.W16a
public import N13.F00
public import N13.F01
public import N13.F02
public import N13.F03
public import N13.F04

/-!
# The value of the identity at one point, 13 points
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- The congruences for a list of moduli. -/
theorem cg_nil {x W : ℤ} : ∀ K ∈ ([] : List Nat), Cg K x W := fun _ h => absurd h List.not_mem_nil

theorem cg_cons {x W : ℤ} {K : Nat} {l : List Nat} (h : Cg K x W) (t : ∀ K ∈ l, Cg K x W) : ∀ K' ∈ K :: l, Cg K' x W :=
  List.forall_mem_cons.2 ⟨h, t⟩

theorem w3_all : ∀ K ∈ Ks, Cg K (sumA (rep3.map fun g => wAll weds (act (Tab 250 e) g))) W3 := 
  cg_cons c37500 <|
  cg_cons c37499 <|
  cg_cons c37493 <|
  cg_cons c37489 <|
  cg_cons c37487 <|
  cg_cons c37483 <|
  cg_cons c37481 <|
  cg_cons c37469 <|
  cg_cons c37463 <|
  cg_cons c37459 <|
  cg_cons c37453 <|
  cg_cons c37451 <|
  cg_cons c37447 <|
  cg_cons c37441 <|
  cg_cons c37439 <|
  cg_cons c37423 <|
  cg_cons c37421 <|
  cg_cons c37409 <|
  cg_cons c37403 <|
  cg_cons c37399 <|
  cg_cons c37397 <|
  cg_cons c37393 <|
  cg_cons c37391 <|
  cg_cons c37379 <|
  cg_cons c37369 <|
  cg_cons c37363 <|
  cg_cons c37361 <|
  cg_cons c37357 <|
  cg_cons c37351 <|
  cg_cons c37343 <|
  cg_cons c37339 <|
  cg_cons c37337 <|
  cg_cons c37327 <|
  cg_cons c37321 <|
  cg_cons c37313 <|
  cg_cons c37309 <|
  cg_cons c37307 <|
  cg_cons c37277 <|
  cg_cons c37273 <|
  cg_cons c37267 <|
  cg_cons c37253 <|
  cg_cons c37249 <|
  cg_cons c37243 <|
  cg_cons c37241 <|
  cg_cons c37231 <|
  cg_cons c37229 <|
  cg_cons c37223 <|
  cg_cons c37217 <|
  cg_cons c37211 <|
  cg_cons c37201 <|
  cg_cons c37199 <|
  cg_cons c37189 <|
  cg_cons c37181 <|
  cg_cons c37171 <|
  cg_cons c37159 <|
  cg_cons c37157 <|
  cg_cons c37153 <|
  cg_cons c37151 <|
  cg_cons c37139 <|
  cg_cons c37133 <|
  cg_cons c37127 <|
  cg_cons c37123 <|
  cg_cons c37117 <|
  cg_cons c37097 <|
  cg_cons c37087 <|
  cg_cons c37073 <|
  cg_cons c37067 <|
  cg_cons c37061 <|
  cg_cons c37057 <|
  cg_cons c37049 <|
  cg_cons c37039 <|
  cg_cons c37021 <|
  cg_cons c37019 <|
  cg_cons c37013 <|
  cg_cons c37003 <|
  cg_cons c36997 <|
  cg_cons c36979 <|
  cg_cons c36977 <|
  cg_cons c36973 <|
  cg_cons c36947 <|
  cg_cons c36943 <|
  cg_cons c36931 <|
  cg_cons c36929 cg_nil

theorem f3_all : ∀ K ∈ KsF, Cg K (ff 13 weds (Tab 250 e19)) F3 := 
  cg_cons k37500 <|
  cg_cons k37499 <|
  cg_cons k37493 <|
  cg_cons k37489 <|
  cg_cons k37487 <|
  cg_cons k37483 <|
  cg_cons k37481 <|
  cg_cons k37469 <|
  cg_cons k37463 <|
  cg_cons k37459 <|
  cg_cons k37453 <|
  cg_cons k37451 <|
  cg_cons k37447 <|
  cg_cons k37441 <|
  cg_cons k37439 <|
  cg_cons k37423 <|
  cg_cons k37421 <|
  cg_cons k37409 <|
  cg_cons k37403 <|
  cg_cons k37399 <|
  cg_cons k37397 <|
  cg_cons k37393 <|
  cg_cons k37391 <|
  cg_cons k37379 <|
  cg_cons k37369 <|
  cg_cons k37363 <|
  cg_cons k37361 <|
  cg_cons k37357 <|
  cg_cons k37351 <|
  cg_cons k37343 <|
  cg_cons k37339 <|
  cg_cons k37337 <|
  cg_cons k37327 <|
  cg_cons k37321 <|
  cg_cons k37313 <|
  cg_cons k37309 <|
  cg_cons k37307 <|
  cg_cons k37277 <|
  cg_cons k37273 <|
  cg_cons k37267 <|
  cg_cons k37253 <|
  cg_cons k37249 <|
  cg_cons k37243 <|
  cg_cons k37241 cg_nil

theorem W3_ok : sumA (rep3.map fun g => wAll weds (act (Tab 250 e) g)) = W3 :=
  w3_eq weds_M copr_ok w3_all (by decide) w3_small

theorem F3_ok : ff 13 weds (Tab 250 e19) = F3 := f_eq weds_M coprF_ok f3_all f3_small

theorem split_bd {d D n m : ℕ} (h : (Nat.ble d D && Nat.blt n m) = true) : d ≤ D ∧ n < m := by
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem f3_val : ff 13 weds (Tab 250 e19) = HE.FP.p3 L3 (pt 250 1) (pt 250 19) (pt 250 361) :=
  F3_ok.trans ((isInt_eq L3_val).symm.trans (p3S_eq L3 250 1 19 361))

/-- The polynomial in three variables is given by its coefficients. -/
theorem ff_poly : ∀ t : Tb ℤ, IsTb t → ff 13 weds t = HE.FP.p3 L3 (t 0 1) (t 0 2) (t 1 2) :=
  fun _ ht => ff_eq (N := 13) (Mx := 13) (b := 250) (l := weds) (L := L3) weds_M (by norm_num) (split_bd L3_bd).1 (split_bd L3_bd).2 f3_val ht

theorem pairs_ok : sumA (pairs.map (pairS 13 250 e)) = (mkInt false pp0N) + (mkInt false pp1N) + (mkInt false pp2N) + (mkInt false pp3N) + (mkInt false pp4N) + (mkInt false pp5N) + (mkInt false pp6N) + (mkInt false pp7N) + (mkInt false pp8N) + (mkInt false pp9N) + (mkInt false pp10N) + (mkInt true pp11N) + (mkInt true pp12N) + (mkInt true pp13N) + (mkInt true pp14N) + (mkInt false pp15N) + (mkInt false pp16N) + (mkInt false pp17N) + (mkInt true pp18N) + (mkInt false pp19N) + (mkInt true pp20N) + (mkInt false pp21N) := by
  rw [pairs_img, show pairImg pairs = pp0L ++ pp1L ++ pp2L ++ pp3L ++ pp4L ++ pp5L ++ pp6L ++ pp7L ++ pp8L ++ pp9L ++ pp10L ++ pp11L ++ pp12L ++ pp13L ++ pp14L ++ pp15L ++ pp16L ++ pp17L ++ pp18L ++ pp19L ++ pp20L ++ pp21L from rfl]
  exact sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (isInt_eq pp0_ok) (isInt_eq pp1_ok)) (isInt_eq pp2_ok)) (isInt_eq pp3_ok)) (isInt_eq pp4_ok)) (isInt_eq pp5_ok)) (isInt_eq pp6_ok)) (isInt_eq pp7_ok)) (isInt_eq pp8_ok)) (isInt_eq pp9_ok)) (isInt_eq pp10_ok)) (isInt_eq pp11_ok)) (isInt_eq pp12_ok)) (isInt_eq pp13_ok)) (isInt_eq pp14_ok)) (isInt_eq pp15_ok)) (isInt_eq pp16_ok)) (isInt_eq pp17_ok)) (isInt_eq pp18_ok)) (isInt_eq pp19_ok)) (isInt_eq pp20_ok)) (isInt_eq pp21_ok)

theorem sqs_ok : sumA (sqs.map (sqS 250 e)) = (mkInt false sp0N) + (mkInt false sp1N) + (mkInt false sp2N) + (mkInt false sp3N) + (mkInt false sp4N) + (mkInt false sp5N) + (mkInt false sp6N) + (mkInt false sp7N) + (mkInt false sp8N) + (mkInt false sp9N) + (mkInt false sp10N) + (mkInt false sp11N) + (mkInt false sp12N) := by
  rw [sqs_img, show sqImg sqs = sp0L ++ sp1L ++ sp2L ++ sp3L ++ sp4L ++ sp5L ++ sp6L ++ sp7L ++ sp8L ++ sp9L ++ sp10L ++ sp11L ++ sp12L from rfl]
  exact sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (isInt_eq sp0_ok) (isInt_eq sp1_ok)) (isInt_eq sp2_ok)) (isInt_eq sp3_ok)) (isInt_eq sp4_ok)) (isInt_eq sp5_ok)) (isInt_eq sp6_ok)) (isInt_eq sp7_ok)) (isInt_eq sp8_ok)) (isInt_eq sp9_ok)) (isInt_eq sp10_ok)) (isInt_eq sp11_ok)) (isInt_eq sp12_ok)

theorem dsqs_ok : sumA (dsqs.map (sqS 250 e)) = (mkInt false dp0N) + (mkInt false dp1N) + (mkInt false dp2N) + (mkInt false dp3N) + (mkInt false dp4N) + (mkInt false dp5N) + (mkInt false dp6N) := by
  rw [sqs_img, show sqImg dsqs = dp0L ++ dp1L ++ dp2L ++ dp3L ++ dp4L ++ dp5L ++ dp6L from rfl]
  exact sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (isInt_eq dp0_ok) (isInt_eq dp1_ok)) (isInt_eq dp2_ok)) (isInt_eq dp3_ok)) (isInt_eq dp4_ok)) (isInt_eq dp5_ok)) (isInt_eq dp6_ok)

theorem Y_ok : sumA (S4.map (p3E L3 250 e)) = (mkInt false yp0N) + (mkInt false yp1N) + (mkInt false yp2N) + (mkInt false yp3N) := by
  rw [show S4 = yp0L ++ yp1L ++ yp2L ++ yp3L from rfl]
  exact sumA_map_append _ _ _ (sumA_map_append _ _ _ (sumA_map_append _ _ _ (isInt_eq yp0_ok) (isInt_eq yp1_ok)) (isInt_eq yp2_ok)) (isInt_eq yp3_ok)

theorem ord_ok : orderOk 18 10 40 e Ord18.L 41659165095 = true := Ord18.ok

theorem num_ok : 2 ^ 250 - 625097922287148380313681093755840388629028 - 1 + 625097922287148380313681093755840388629028 < 2 ^ 250 := by norm_num

/-- **All coefficients of the difference of the two sides are tiny.** -/
theorem small : nrm (resid C) ≤ 41659165095 * 625097922287148380313681093755840388629028 :=
  small_of (C := C) (Mx := 13) (D := 18) (r := 10) (h := 40) (A := 41659165095) (b := 250) (δ := 625097922287148380313681093755840388629028) (k := 14)
    (n := 2 ^ 250 - 625097922287148380313681093755840388629028 - 1) (e := e) (Lo := Ord18.L) (L := L3)
    rfl weds_ok weds_M ord_ok (by norm_num) (and_bb ⟨(split_bb bound_ok).1, (split_bb bound_ok).2⟩) num_ok pairs_ok sqs_ok dsqs_ok W3_ok ff_poly Y_ok digits_ok

end HE.FP.N13
