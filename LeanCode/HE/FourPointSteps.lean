module

public import HE.FourPointOrder

/-!
# The order of the monomials: a check in parts

For large degrees the list of `orderOk` is checked in parts. The images of the weights are packed into six numbers, so one product
gives the slots of all images of an exponent. The number `T` contains the sums of the bounds of all lines; as no line before a line `l`
uses the slot of `l`, the condition for `l` can be read from `T`.
-/

@[expose] public section

namespace HE.FP

/-- The images of the weights, with 16 bits for a weight. -/
def packW : List E6 → E6
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | e :: E =>
    match packW E with
    | ⟨b0, b1, b2, b3, b4, b5⟩ => ⟨e.x0 + 65536 * b0, e.x1 + 65536 * b1, e.x2 + 65536 * b2, e.x3 + 65536 * b3, e.x4 + 65536 * b4, e.x5 + 65536 * b5⟩

/-- The slots `v` of `n` images: the slots as the ones of a binary number, and the sum of the powers. -/
def scan (h : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, u, o => (u, o)
  | n + 1, v, u, o => scan h n (Nat.shiftRight v 16) (Nat.lor u (Nat.pow 2 (Nat.mod v 65536)))
      (Nat.add o (Nat.pow 2 (Nat.mul h (Nat.mod v 65536))))

/-- Some lines: `u` are the slots in use, `s` is the sum of the bounds. -/
def run3 (h T : Nat) (W : E6) : List Ln → Nat → Nat → Option (Nat × Nat)
  | [], u, s => some (u, s)
  | l :: L, u, s => bif Nat.testBit u l.w then none else
    match scan h 24 (l.m.dot W) u 0 with
    | (u', o) => bif Nat.ble (Nat.add 24 (Nat.mod (Nat.shiftRight T (Nat.mul h l.w)) (Nat.pow 2 h)))
        (Nat.mul 2 (Nat.mul l.a (Nat.mod (Nat.shiftRight o (Nat.mul h l.w)) (Nat.pow 2 h)))) then
      run3 h T W L u' (Nat.add s (Nat.mul l.a o)) else none

/-- Compares two numbers with the result. -/
def isPair (x : Option (Nat × Nat)) (u s : Nat) : Bool :=
  match x with
  | some (a, b) => Nat.beq a u && Nat.beq b s
  | none => false

/-- Compares a number with the result. -/
def isNat (x : Option Nat) (u : Nat) : Bool :=
  match x with
  | some a => Nat.beq a u
  | none => false

/-- The degree of an exponent. -/
def E6.deg (m : E6) : Nat :=
  match m with
  | ⟨a0, a1, a2, a3, a4, a5⟩ => Nat.add a0 (Nat.add a1 (Nat.add a2 (Nat.add a3 (Nat.add a4 a5))))

/-- All degrees are at most `D`. -/
def degs (D : Nat) : List Ln → Bool
  | [] => true
  | l :: L => Nat.ble l.m.deg D && degs D L

/-- All weights are at most `M`. -/
def wts (M : Nat) (e : E6) : Bool :=
  Nat.ble e.x0 M && (Nat.ble e.x1 M && (Nat.ble e.x2 M && (Nat.ble e.x3 M && (Nat.ble e.x4 M && Nat.ble e.x5 M))))

/-- The part of `cover` with the first entry `a0`. -/
def coverAt (D r u a0 : Nat) : Bool :=
  allLe (min a0 (D - a0)) fun a1 => allLe (min a1 (D - a0 - a1)) fun a2 =>
    allLe (min a1 (D - a0 - a1 - a2)) fun a3 => allLe (min a1 (D - a0 - a1 - a2 - a3)) fun a4 =>
      allLe (min a0 (D - a0 - a1 - a2 - a3 - a4)) fun a5 => look r u ⟨a0, a1, a2, a3, a4, a5⟩ || S4.any fun σ => look r u (E6.perm ⟨a0, a1, a2, a3, a4, a5⟩ σ)

/-- The part of `cover` with the first entries `a, …, a + n - 1`. -/
def coverFrom (D r u a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => coverAt D r u (a + n) && coverFrom D r u a n

/-- A part of the list passed the check. -/
structure Part (h T : Nat) (W : E6) (r D : Nat) (L : List Ln) (u s v a u' s' v' a' : Nat) : Prop where
  run : run3 h T W L u s = some (u', s')
  codes : codes r L v = some v'
  deg : degs D L = true
  sum : suma L a = a'

theorem isPair_eq {x : Option (Nat × Nat)} {u s : Nat} (h : isPair x u s = true) : x = some (u, s) := by
  cases x with
  | none => cases h
  | some p =>
    obtain ⟨a, b⟩ := p
    have h : (Nat.beq a u && Nat.beq b s) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem isNat_eq {x : Option Nat} {u : Nat} (h : isNat x u = true) : x = some u := by
  cases x with
  | none => cases h
  | some a => rw [Nat.eq_of_beq_eq_true h]

theorem run3_append (h T : Nat) (W : E6) (L' : List Ln) : ∀ (L : List Ln) (u s u' s' : Nat), run3 h T W L u s = some (u', s') →
    run3 h T W (L ++ L') u s = run3 h T W L' u' s'
  | [], u, s, u', s', e => by injection e with e; injection e with e1 e2; subst e1; subst e2; rfl
  | l :: L, u, s, u', s', e => by
    rw [List.cons_append]
    rw [run3] at e ⊢
    generalize scan h 24 (l.m.dot W) u 0 = p at e ⊢
    obtain ⟨x, o⟩ := p
    cases h1 : Nat.testBit u l.w with
    | true => rw [h1] at e; cases e
    | false =>
      rw [h1, cond_false] at e
      rw [cond_false]
      dsimp only at e ⊢
      cases h2 : Nat.ble (Nat.add 24 (Nat.mod (Nat.shiftRight T (Nat.mul h l.w)) (Nat.pow 2 h)))
        (Nat.mul 2 (Nat.mul l.a (Nat.mod (Nat.shiftRight o (Nat.mul h l.w)) (Nat.pow 2 h)))) with
      | false => rw [h2] at e; cases e
      | true => rw [h2, cond_true] at e; rw [cond_true]; exact run3_append h T W L' L _ _ _ _ e

theorem codes_append (r : Nat) (L' : List Ln) : ∀ (L : List Ln) (u u' : Nat), codes r L u = some u' → codes r (L ++ L') u = codes r L' u'
  | [], u, u', e => by injection e with e; subst e; rfl
  | l :: L, u, u', e => by
    rw [List.cons_append]
    rw [codes] at e ⊢
    cases h1 : small r l.m with
    | false => rw [h1] at e; cases e
    | true => rw [h1, cond_true] at e; rw [cond_true]; exact codes_append r L' L _ _ e

theorem degs_append (D : Nat) (L' : List Ln) : ∀ L : List Ln, degs D (L ++ L') = (degs D L && degs D L')
  | [] => rfl
  | l :: L => by rw [List.cons_append, degs, degs, degs_append D L' L, Bool.and_assoc]

theorem suma_append (L' : List Ln) : ∀ (L : List Ln) (s : Nat), suma (L ++ L') s = suma L' (suma L s)
  | [], _ => rfl
  | _ :: L, _ => suma_append L' L _

theorem Part.append {h T : Nat} {W : E6} {r D : Nat} {L L' : List Ln} {u s v a u' s' v' a' x y z t : Nat}
    (p : Part h T W r D L u s v a u' s' v' a') (q : Part h T W r D L' u' s' v' a' x y z t) : Part h T W r D (L ++ L') u s v a x y z t :=
  ⟨by rw [run3_append _ _ _ _ _ _ _ _ _ p.run]; exact q.run, by rw [codes_append _ _ _ _ _ p.codes]; exact q.codes,
    by rw [degs_append, p.deg, q.deg]; rfl, by rw [suma_append, p.sum, q.sum]⟩

end HE.FP
