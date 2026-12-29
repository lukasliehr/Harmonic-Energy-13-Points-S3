module

public import N13.Base

/-!
# The size of the coefficients of the kernels for pairs of pairs at four points
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- A bound is given by its two components. -/
theorem bd_eq {x : Bd} {n d : ℕ} (h : (Nat.beq x.n n && Nat.beq x.d d) = true) : x = ⟨n, d⟩ := by
  rw [Bool.and_eq_true] at h
  cases x
  rw [Bd.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

/-- The kernels for pairs of pairs that share a point, from the values of the two parts. -/
theorem ffT_of {N Mx : ℕ} {l : List WB} {t : Tb Bd} {x y : Bd} (h : wAllT Mx l (act t (mk4 0 1 0 2)) = x) (k : wAllT Mx l (act t (mk4 0 1 0 1)) = y) :
    ffT N Mx l t = (((4 * (N - 2) : Nat) : Int) : Bd) * x + ((2 : Int) : Bd) * y := by
  rw [ffT, h, k]

theorem ffB_of {N Mx b D : ℕ} {l : List WB} {L : List (List (List ℤ))} {x : Bd} (h : ffT N Mx l tbB = x)
    (k : (Nat.ble (x - HE.FP.p3 L ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩).d D && Nat.blt (x - HE.FP.p3 L ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩).n b) = true) :
    (Nat.ble (ffB N Mx l L).d D && Nat.blt (ffB N Mx l L).n b) = true := by
  rw [ffB, h]
  exact k

theorem crtOk_of {w c Q : ℕ} {Ks : List ℕ} {x y : Bd} (h : x = y) (k : crtOk w c Q y Ks = true) : crtOk w c Q x Ks = true := h ▸ k

/-- The kernels for pairs of pairs at four points. -/
theorem wv0 : wAllT 13 weds tbB = ⟨17248639586339176440663505838183914974166612416123797746227702792775656, 18⟩ := bd_eq (by decide +kernel)

end HE.FP.N13
