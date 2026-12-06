/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.EnergyNorm

/-!
# Matrix energy pairing and spectral norm bounds

A positive semidefinite matrix induces an energy pairing, and a positive definite
matrix induces an energy norm with two-sided bounds in terms of the real spectrum.
-/

public section

open scoped Matrix.Energy

universe u v

/- Definition 3.3 (1). A positive semidefinite matrix `A` induces the pairing
`f₁ᵀ A f₂` on real Euclidean vectors, which may be degenerate. A positive
definite matrix induces the norm given by the square root of the diagonal pairing.
Mathlib supplies the induced structures on coordinate functions. -/
#check (@_root_.Matrix.toInnerProductSpace :
  ∀ {n : Type u} {𝕜 : Type v} [Fintype n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) (hA : @Matrix.PosSemidef n 𝕜 _ RCLike.toPartialOrder _ A),
    @InnerProductSpace 𝕜 (n → 𝕜) _ (A.toSeminormedAddCommGroup hA))

#check (@_root_.Matrix.toNormedAddCommGroup :
  ∀ {n : Type u} {𝕜 : Type v} [Fintype n] [RCLike 𝕜]
    (A : Matrix n n 𝕜),
    @Matrix.PosDef n 𝕜 _ RCLike.toPartialOrder _ A → NormedAddCommGroup (n → 𝕜))

#check (_root_.Matrix.energyInner :
  ∀ {n : Type u} [Fintype n] (A : Matrix n n ℝ),
    A.PosSemidef → EuclideanSpace ℝ n → EuclideanSpace ℝ n → ℝ)

#check (_root_.Matrix.energyNorm :
  ∀ {n : Type u} [Fintype n] (A : Matrix n n ℝ), A.PosDef → EuclideanSpace ℝ n → ℝ)

/- vogel | Chap03.Definition_3_3 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_3
Definition 3.3 (2). For a positive-definite real matrix, the energy norm is
bounded below by the Euclidean norm scaled by the square root of the infimum
of the real spectrum. For a nonempty index type, this is the smallest spectral
value. For an empty index type, every vector is zero and both norms vanish. -/
#check (_root_.Matrix.energyNorm_lowerBound :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    Real.sqrt (sInf (spectrum ℝ A)) * ‖f‖ ≤ ‖f‖_[A, hA])

/- Definition 3.3 (3). For a positive-definite real matrix, the energy norm is
bounded above by the Euclidean norm scaled by the square root of the supremum
of the real spectrum. For a nonempty index type, this is the largest spectral
value. The inequality also holds for the empty index type. -/
#check (_root_.Matrix.energyNorm_upperBound :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    ‖f‖_[A, hA] ≤ Real.sqrt (sSup (spectrum ℝ A)) * ‖f‖)
