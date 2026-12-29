module

public import HE.FourPointFast

/-!
# The four-point identity: evaluation modulo `2 ^ K - 1`

The value of the identity at `t_p = 2 ^ (b * e_p)` is a very large number. Modulo `M = 2 ^ K - 1` every power of two is a power of two with an
exponent below `K`, so the parts of the value can be computed with short numbers. `pairM`, `sqM`, `wedM` are the values of the three kinds of
blocks at one image of the point; they are congruent to the values of the fast evaluation in `HE.FourPointFast`.

This is a file without Mathlib.
-/

@[expose] public section

namespace HE.FP

section

variable (K M : Nat)

/-- A smaller number with the same rest modulo `M = 2 ^ K - 1`. -/
def fo (n : Nat) : Nat := Nat.add (Nat.land n M) (Nat.shiftRight n K)

/-- The same for an integer. -/
def rd (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat (fo K M n)
  | .negSucc n => Int.negOfNat (fo K M (Nat.succ n))

/-- The exponent of a power of two. -/
def xp (b e : Nat) : Nat := Nat.mod (Nat.mul b e) K

/-- A power of two. -/
def pm (b e : Nat) : Int := .ofNat (Nat.pow 2 (xp K b e))

/-! ## Kernels around a pair -/

/-- The value of a function of a third point. -/
def pfM (b : Nat) (eps : Bool) (s a h : Nat) (f : Nat × Nat × Nat) : Int :=
  match f with
  | (p, q, r) =>
    bif eps then .ofNat (Nat.add (Nat.pow 2 (xp K b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul p a) (Nat.mul q h)))))
        (Nat.pow 2 (xp K b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul q a) (Nat.mul p h))))))
    else Int.subNatNat (Nat.pow 2 (xp K b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul p a) (Nat.mul q h)))))
        (Nat.pow 2 (xp K b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul q a) (Nat.mul p h)))))

/-- The Chebyshev recursion. -/
def chM (c r : Int) : Nat → Int × Int
  | 0 => (1, c)
  | n + 1 => ((chM c r n).2, rd K M (2 * c * (chM c r n).2 - r * (chM c r n).1))

/-- A power. -/
def pwM (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => rd K M (x * pwM x n)

/-- The kernels around the pair `0, 1`, summed over the four permutations that keep the pairs `0, 1` and `2, 3`. -/
def pairM (N b : Nat) (B : PB) (E : E6) : Int :=
  match pcols B.w (Nat.pow 2 B.w) (ofs B.w) B.cols (B.fn.map (pfM K b B.eps E.x0 E.x1 E.x3)) (B.fn.map (pfM K b B.eps E.x0 E.x2 E.x4))
    (sumA (B.fn.map (pfM K b B.eps E.x0 E.x1 E.x3))) (sumA (B.fn.map (pfM K b B.eps E.x0 E.x2 E.x4))) 0 0 0 with
  | (x, y, z) => rd K M (2 * (rd K M (wt (pm K b E.x0) B.wt) *
      rd K M (2 * ((N - 3 : Nat) : Int) * ((chM K M (rd K M (cc (pm K b E.x0) (pm K b E.x1) (pm K b E.x2) (pm K b E.x3) (pm K b E.x4) (pm K b E.x5)))
          (rd K M (rd K M (rr (pm K b E.x0) (pm K b E.x1) (pm K b E.x3)) * rd K M (rr (pm K b E.x0) (pm K b E.x2) (pm K b E.x4)))) B.m).1 * rd K M x)
        + (pwM K M (rd K M (rr (pm K b E.x0) (pm K b E.x1) (pm K b E.x3))) B.m * rd K M y
          + pwM K M (rd K M (rr (pm K b E.x0) (pm K b E.x2) (pm K b E.x4))) B.m * rd K M z))))

/-! ## Squares -/

/-- The sum of the powers over the images of the weights, positive and negative part. -/
def orbM (b : Nat) (m : Mo) : List (Bool × E6) → Nat → Nat → Int
  | [], p, n => Int.subNatNat p n
  | x :: H, p, n =>
    match x with
    | (c, E) =>
      match c with
      | true => orbM b m H (Nat.add p (Nat.pow 2 (xp K b (m.dot E)))) n
      | false => orbM b m H p (Nat.add n (Nat.pow 2 (xp K b (m.dot E))))

/-- The values of the functions of a block of squares. -/
def sfnM (b : Nat) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : List Int :=
  B.fn.map fun f => sumA (f.map fun m => m.c * orbM K b m (grpF B.grp e g) 0 0)

/-- A block of squares at one image. -/
def sqM (b : Nat) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : Int :=
  rd K M (scols B.w (Nat.pow 2 B.w) (ofs B.w) B.cols (sfnM K b e B g) (sumA (sfnM K b e B g)) 0)

/-! ## Wedge blocks -/

/-- The difference of two numbers; `Z` is a multiple of `M`. -/
def sb (Z p n : Nat) : Nat :=
  match Nat.ble n Z with
  | true => fo K M (Nat.add p (Nat.sub Z n))
  | false => fo K M (Nat.add p (Nat.mul n (Nat.pred M)))

/-- The exponents of the products in the recursion: `ℓ₀, …, ℓ₃, S, T, S T, ℓ₁ ℓ₂, ℓ₀ ℓ₃`. -/
structure Xp where
  /-- `ℓ₀` -/
  l0 : Nat
  /-- `ℓ₁` -/
  l1 : Nat
  /-- `ℓ₂` -/
  l2 : Nat
  /-- `ℓ₃` -/
  l3 : Nat
  /-- `S` -/
  s : Nat
  /-- `T` -/
  t : Nat
  /-- `S T` -/
  st : Nat
  /-- `ℓ₁ ℓ₂` -/
  u : Nat
  /-- `ℓ₀ ℓ₃` -/
  v : Nat

/-- The sum of the terms with the sign `+` in one step. -/
def spl (X : Xp) (p0 p1 p2 p3 q03 q12 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.shiftLeft p0 X.l0) (Nat.shiftLeft p1 X.l1)) (Nat.add (Nat.shiftLeft p2 X.l2) (Nat.shiftLeft p3 X.l3)))
    (Nat.add (Nat.shiftLeft q03 X.u) (Nat.shiftLeft q12 X.v))

/-- The sum of the terms with the sign `-` and the factor `2`. -/
def smi (X : Xp) (q01 q23 q02 q13 q03 q12 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.add q01 q23) X.t) (Nat.shiftLeft (Nat.add q02 q13) X.s)) (Nat.shiftLeft (Nat.add q03 q12) X.st))
    (Nat.add (Nat.shiftLeft q03 X.v) (Nat.shiftLeft q12 X.u))

/-- One step for the first components, if `Δ = 0`. -/
def st0 (Z : Nat) (X : Xp) : Stp Nat := fun p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 =>
  sb K M Z (Nat.mul 2 (spl X p0 p1 p2 p3 q03 q12))
    (Nat.add (Nat.add (Nat.add q00 q11) (Nat.add q22 q33)) (Nat.mul 2 (smi X q01 q23 q02 q13 q03 q12)))

/-- One step for the pairs; `D` is the determinant. -/
def st2 (Z : Nat) (X : Xp) (D : Nat) : Stp (Nat × Nat) := fun p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 =>
  (sb K M Z (Nat.mul 2 (Nat.add (spl X p0.1 p1.1 p2.1 p3.1 q03.1 q12.1) (Nat.mul D q12.2)))
      (Nat.add (Nat.add (Nat.add q00.1 q11.1) (Nat.add q22.1 q33.1))
        (Nat.mul 2 (Nat.add (smi X q01.1 q23.1 q02.1 q13.1 q03.1 q12.1) (Nat.mul D q03.2)))),
    sb K M Z (Nat.mul 2 (Nat.add (spl X p0.2 p1.2 p2.2 p3.2 q03.2 q12.2) q12.1))
      (Nat.add (Nat.add (Nat.add q00.2 q11.2) (Nat.add q22.2 q33.2))
        (Nat.mul 2 (Nat.add (smi X q01.2 q23.2 q02.2 q13.2 q03.2 q12.2) q03.1))))

/-- The sum of the terms of a kernel. -/
def kvM {P : Type} (z : P) (pr : P → Nat) (L : Lv P) : List Tm → Nat → Nat → Int
  | [], p, n => Int.subNatNat p n
  | x :: T, p, n =>
    match x with
    | (c, i, j, l) =>
      match c with
      | .ofNat c => kvM z pr L T (Nat.add p (Nat.mul c (pr (g3 z L i j l)))) n
      | .negSucc c => kvM z pr L T p (Nat.add n (Nat.mul (Nat.succ c) (pr (g3 z L i j l))))

/-- The values of the packed polynomials of a column. -/
def polyM (b w top e : Nat) (c : List Nat) : List Int :=
  c.map fun P => dot w (Nat.pow 2 w) ((List.range top).map fun k => pm K b (Nat.mul e k)) P 0 0
    - ofs w * sumA ((List.range top).map fun k => pm K b (Nat.mul e k))

/-- The sum of the wedge blocks at one image, from the table `V` of the levels. -/
def wedM {P : Type} (z : P) (pr : P → Nat) (V : List (Lv P)) (b s t : Nat) (l : List WB) : Int :=
  rd K M (sumA (l.map fun B => rd K M (sumA (B.cols.map fun c =>
    ip (polyM K b B.w B.top s c) (B.tm.map fun row =>
      rd K M (ip (row.map fun T => kvM z pr (V.getD (B.n + 2 * B.m) []) T 0 0) (polyM K b B.w B.top t c)))))))

/-- The exponents for the table of an image. -/
def xps (b : Nat) (E : E6) (σ : Fin 4 → Fin 4) : Xp :=
  match E.at (σ 0) (σ 2), E.at (σ 0) (σ 3), E.at (σ 1) (σ 2), E.at (σ 1) (σ 3), E.at (σ 0) (σ 1), E.at (σ 2) (σ 3) with
  | l0, l1, l2, l3, s, t => ⟨xp K b l0, xp K b l1, xp K b l2, xp K b l3, xp K b s, xp K b t, xp K b (s + t), xp K b (l1 + l2), xp K b (l0 + l3)⟩

/-- The wedge blocks at an image with a common point. -/
def wed0 (Z b Mx : Nat) (E : E6) (σ : Fin 4 → Fin 4) (l : List WB) : Int :=
  wedM K M 0 (fun n => n) (gTab 0 1 (st0 K M Z (xps K b E σ)) Mx) b (E.at (σ 0) (σ 1)) (E.at (σ 2) (σ 3)) l

/-- The wedge blocks at an image with four points; `D` is the determinant modulo `M`. -/
def wed2 (Z b Mx D : Nat) (E : E6) (σ : Fin 4 → Fin 4) (l : List WB) : Int :=
  wedM K M (0, 0) (fun n => n.1) (gTab (0, 0) (1, 0) (st2 K M Z (xps K b E σ) D) Mx) b (E.at (σ 0) (σ 1)) (E.at (σ 2) (σ 3)) l

/-- The rest modulo `M` is `r`. -/
def isRes (x : Int) (r : Nat) : Bool :=
  match x with
  | .ofNat n => Nat.beq (Nat.mod n M) r
  | .negSucc n => Nat.beq (Nat.mod (Nat.add (Nat.succ n) r) M) 0

end

/-! ## Bounds for the wedge blocks -/

section generic

variable {A : Type} [Add A] [Mul A] [Sub A] [IntCast A]

/-- The sum of the wedge blocks. -/
def wAll (l : List WB) (t : Tb A) : A := sumA (l.map fun B => wedQ B t)

/-- The same, read from the table of the levels. -/
def wAllT (Mx : Nat) (l : List WB) (t : Tb A) : A :=
  (fun V : List (Lv (A × A)) => sumA (l.map fun B => sumA (B.cols.map fun c =>
    ip (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 0 1)))))
      (B.tm.map fun row => ip (row.map fun T => wKf T (V.getD (B.n + 2 * B.m) []))
        (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3))))))))) (wTab Mx (wd t))

/-- The shares of the pairs with a common point. -/
def ff (N : Nat) (l : List WB) (t : Tb A) : A :=
  (((4 * (N - 2) : Nat) : Int) : A) * wAll l (act t (mk4 0 1 0 2)) + ((2 : Int) : A) * wAll l (act t (mk4 0 1 0 1))

/-- The same, read from the tables of the levels. -/
def ffT (N Mx : Nat) (l : List WB) (t : Tb A) : A :=
  (((4 * (N - 2) : Nat) : Int) : A) * wAllT Mx l (act t (mk4 0 1 0 2)) + ((2 : Int) : A) * wAllT Mx l (act t (mk4 0 1 0 1))

/-- The identity, with the wedge blocks read from the tables of the levels. -/
def totalT (Mx : Nat) (C : Cert) (t : Tb A) : A :=
  pev C.tgt (t 0 1) - (C.lam : A) - sumA (C.pair.map fun B => pairP C.N B t) - sumA (C.lev.map fun B => levP C.N B t)
    - sumA (C.sq.map fun B => sqP B t) - gd t * sumA (C.dsq.map fun B => sqP B t)
    - (((((C.N - 3) * (C.N - 2) : Nat) : Int) : A) * wAllT Mx C.wed t + ffT C.N Mx C.wed t)

/-- A polynomial in one variable with coefficients in a type. -/
def pvl {α : Type} (f : α → A) (x : A) : List α → A
  | [] => ((0 : Int) : A)
  | a :: l => f a + x * pvl f x l

/-- A polynomial in three variables. -/
def p3 (L : List (List (List Int))) (x y z : A) : A := pvl (pvl (pvl (fun c : Int => (c : A)) z) y) x L

end generic

/-- Multiplication by a power of two. -/
def shl (x : Int) (k : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (Nat.shiftLeft n k)
  | .negSucc n => Int.negOfNat (Nat.shiftLeft (Nat.succ n) k)

/-- A polynomial at a power of two. -/
def pvS {α : Type} (f : α → Int) (k : Nat) : List α → Int
  | [] => 0
  | a :: l => f a + shl (pvS f k l) k

/-- A polynomial in three variables at powers of two. -/
def p3S (L : List (List (List Int))) (b i j k : Nat) : Int :=
  pvS (pvS (pvS (fun c => c) (Nat.mul b k)) (Nat.mul b j)) (Nat.mul b i) L

/-- The polynomial at one image of the weights. -/
def p3E (L : List (List (List Int))) (b : Nat) (e : E6) (σ : Fin 4 → Fin 4) : Int :=
  p3S L b (e.at (σ 0) (σ 1)) (e.at (σ 0) (σ 2)) (e.at (σ 1) (σ 2))

end HE.FP
