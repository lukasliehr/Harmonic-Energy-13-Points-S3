import Mathlib
import HE.Euclidean
import N13.Main

/-!
# The minimal harmonic energy of 13 points on the three-sphere

The *harmonic energy* of distinct points on the unit sphere `S³` of `ℝ⁴` is the sum of `1 / |x - y|²`
over all pairs of points. Which positions of `n` points have the least energy? This file states the
solution for `n = 13`: thirteen points that form a square grid on a torus are the best configuration.
It is unique up to orthogonal transformations and relabelling of the points, and its energy is
`208 / 5 = 41.6` (`minimal_energy_13_points`).

The definitions and the statement are the same as in `Showcase.lean`. The proof uses the theorem
`HE.harmonic13` of the library, which says the same in terms of coordinates and orthogonal matrices;
`HE.Euclidean` translates it into the language of Euclidean space.
-/

noncomputable section

namespace HarmonicEnergy13

/-! ## Configurations and their energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Thirteen distinct points on the unit sphere `S³` of `ℝ⁴`. The points have the labels `0, …, 12`,
and `Y i` is the point with the label `i`. -/
def IsConfiguration (Y : Fin 13 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy: the sum of `1 / |x - y|²` over all pairs of points. -/
def energy (Y : Fin 13 → Point) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- The points of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 13)` is the type of the permutations
of the labels `0, …, 12`. -/
def Congruent (Y Z : Fin 13 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 13)), ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the least possible energy, and the configurations with the same
energy are exactly its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 13 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    energy Z ≤ energy Y ∧ (energy Y = energy Z ↔ Congruent Y Z)

/-! ## A square grid on a torus -/

/-- Thirteen points on a torus. With `ℝ⁴ = ℂ²` and `ω = exp (2 π i / 13)` the point with the label `j`
is `(ω^j, ω^(5 j)) / √2`. Lines between the points with the largest inner product divide the torus into
thirteen squares. Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`. -/
def X (j : Fin 13) : Point :=
  !₂[Real.cos (2 * Real.pi * j / 13) / √2, Real.sin (2 * Real.pi * j / 13) / √2,
    Real.cos (2 * Real.pi * (5 * j) / 13) / √2, Real.sin (2 * Real.pi * (5 * j) / 13) / √2]

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 13 points on `S³`.** The configuration `X` has the following
properties.

* No 13 distinct points of the sphere have a smaller energy than `X`, and a configuration `Y` has
  the same energy exactly when it arises from `X` by an orthogonal transformation and a relabelling
  of the points.
* The energy of `X` is `208 / 5`. -/
theorem minimal_energy_13_points :
    IsUniqueMinimizer X ∧ energy X = 208 / 5 := by
  obtain ⟨unique, value⟩ := HE.harmonic13
  -- the coordinates of the points
  have coordinates : ∀ i k, X i k = HE.X13 i k := fun i k => by
    fin_cases k
    · change Real.cos _ / √2 = 1 / √2 * Real.cos _
      ring
    · change Real.sin _ / √2 = 1 / √2 * Real.sin _
      ring
    · change Real.cos _ / √2 = 1 / √2 * Real.cos _
      ring
    · change Real.sin _ / √2 = 1 / √2 * Real.sin _
      ring
  refine ⟨HE.euclidean unique coordinates, ?_⟩
  exact ((HE.euclideanEnergy_eq X).trans
    (congrArg HE.energy (funext fun i => funext fun k => coordinates i k))).trans value

end HarmonicEnergy13

/-- info: 'HarmonicEnergy13.minimal_energy_13_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HarmonicEnergy13.minimal_energy_13_points
