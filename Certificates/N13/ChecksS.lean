module

public import N13.Base

/-!
# The size of the coefficients of the squares
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- The bound `x` is at most `a`, and the degree at most `D`. -/
def Le (x : Bd) (D a : ℕ) : Prop := x.d ≤ D ∧ x.n ≤ a

theorem Le.sub {x y : Bd} {D a b : ℕ} (h : Le x D a) (k : Le y D b) : Le (x - y) D (a + b) :=
  ⟨max_le h.1 k.1, Nat.add_le_add h.2 k.2⟩

theorem Le.add {x y : Bd} {D a b : ℕ} (h : Le x D a) (k : Le y D b) : Le (x + y) D (a + b) :=
  ⟨max_le h.1 k.1, Nat.add_le_add h.2 k.2⟩

theorem Le.nil {α : Type} {f : α → Bd} {D : ℕ} : Le (sumA (([] : List α).map f)) D 0 := ⟨Nat.zero_le _, le_rfl⟩

theorem Le.cons {α : Type} {f : α → Bd} {D a b : ℕ} {x : α} {l : List α} (h : Le (f x) D a) (k : Le (sumA (l.map f)) D b) :
    Le (sumA ((x :: l).map f)) D (a + b) := h.add k

theorem split_bb {d D n m : ℕ} (h : (Nat.ble d D && Nat.ble n m) = true) : d ≤ D ∧ n ≤ m := by
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem and_bb {d D n m : ℕ} (h : d ≤ D ∧ n ≤ m) : (Nat.ble d D && Nat.ble n m) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2⟩


theorem s0_b : Le (sqP s0 tbB) 18 6629010124264426815053438940539501589937839953551733411577866667525501696 := split_bb (by decide +kernel)

theorem s1_b : Le (sqP s1 tbB) 18 1443590838891983387056614621491435869637426937377386186570692505070653248 := split_bb (by decide +kernel)

theorem s2_b : Le (sqP s2 tbB) 18 4758220647763398242204961973883304153089441524297284687547188725882945024 := split_bb (by decide +kernel)

theorem s3_b : Le (sqP s3 tbB) 18 11592845518688641871154303530801787121787563427792889136437938617457941968 := split_bb (by decide +kernel)

theorem s4_b : Le (sqP s4 tbB) 18 13223655505120873848964333312853127181569223342005205513775825204036953440 := split_bb (by decide +kernel)

theorem sq5_b {D a0 a1 a2 a3 a4 : ℕ} {x0 x1 x2 x3 x4 : SB} {t : Tb Bd} (h0 : Le (sqP x0 t) D a0) (h1 : Le (sqP x1 t) D a1) (h2 : Le (sqP x2 t) D a2)
    (h3 : Le (sqP x3 t) D a3) (h4 : Le (sqP x4 t) D a4) :
    Le (sumA ([x0, x1, x2, x3, x4].map fun B => sqP B t)) D (a0 + (a1 + (a2 + (a3 + (a4 + 0))))) :=
  Le.cons h0 (Le.cons h1 (Le.cons h2 (Le.cons h3 (Le.cons h4 Le.nil))))

theorem sqs_b : Le (sumA (C.sq.map fun B => sqP B tbB)) 18 (6629010124264426815053438940539501589937839953551733411577866667525501696 + (1443590838891983387056614621491435869637426937377386186570692505070653248 + (4758220647763398242204961973883304153089441524297284687547188725882945024 + (11592845518688641871154303530801787121787563427792889136437938617457941968 + (13223655505120873848964333312853127181569223342005205513775825204036953440 + 0))))) :=
  sq5_b (x0 := s0) (x1 := s1) (x2 := s2) (x3 := s3) (x4 := s4) s0_b s1_b s2_b s3_b s4_b

end HE.FP.N13
