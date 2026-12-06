/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.PosDef

/-!
# Matrix energy inner product and norm

A positive semidefinite matrix induces an energy pairing on real Euclidean
vectors, and a positive definite matrix induces an energy norm. The scope
`Matrix.Energy` provides the notation `⟪f₁, f₂⟫_[A, hA]` and `‖f‖_[A, hA]`.
-/

universe u

/- The `A`-energy inner product on `EuclideanSpace ℝ n` comes from the canonical
inner-product-space structure induced by the positive semidefinite matrix `A`. -/
#check (_root_.Matrix.energyInner :
  ∀ {n : Type u} [Fintype n] (A : Matrix n n ℝ),
    A.PosSemidef → EuclideanSpace ℝ n → EuclideanSpace ℝ n → ℝ)

/- vogel | Chap03.Definition_3_3 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_3.EnergyNorm
The `A`-energy norm on `EuclideanSpace ℝ n` comes from the canonical norm
induced by the positive definite matrix `A`. -/
#check (_root_.Matrix.energyNorm :
  ∀ {n : Type u} [Fintype n] (A : Matrix n n ℝ), A.PosDef → EuclideanSpace ℝ n → ℝ)

/- The induced pairing is the Euclidean inner product with `A` applied to the
second vector. Self-adjointness gives the formula with `A` on the first vector. -/
#check (_root_.Matrix.energyInner_eq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (f₁ f₂ : EuclideanSpace ℝ n),
    Matrix.energyInner A hA f₁ f₂ = inner ℝ (A.toEuclideanLin f₁) f₂)

/- By definition, the `A`-energy norm is the square root of the `A`-energy inner
product of a vector with itself. -/
#check (_root_.Matrix.energyNorm_eq_sqrt_energyInner :
  ∀ {n : Type u} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    Matrix.energyNorm A hA f = Real.sqrt (Matrix.energyInner A hA.posSemidef f f))
