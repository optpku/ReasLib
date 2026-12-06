/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.SecondMomentMatrix.Basic

/-!
# The autocorrelation matrix

The scoped notation `Γ[X; μ]` denotes the uncentered second-moment matrix of a real random vector.
-/

public section

namespace ProbabilityTheory

universe u v

/-- Scoped notation for the autocorrelation matrix `Γ[X; μ]` from Definition 4.27. -/
scoped notation "Γ[" X "; " μ "]" => _root_.ProbabilityTheory.secondMomentMatrix μ X

/- vogel | Chap04.Definition_4_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_27.SecondMoment
The autocorrelation matrix `Γ[X; μ]` of a real random vector is the textbook object `ΓXX`,
with entries given by the uncentered coordinate second moments `∫ ω, X ω i * X ω j ∂μ`.
-/
#check (@_root_.ProbabilityTheory.secondMomentMatrix :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v},
    MeasureTheory.Measure Ω → (Ω → EuclideanSpace ℝ n) → Matrix n n ℝ)

/- The entries of `Γ[X; μ]` are the uncentered coordinate second moments
`∫ ω, X ω i * X ω j ∂μ`. -/
#check (@_root_.ProbabilityTheory.secondMomentMatrix_apply :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v}
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} (i j : n),
    _root_.ProbabilityTheory.secondMomentMatrix μ X i j = ∫ ω, X ω i * X ω j ∂μ)

/- Transposing `Γ[X; μ]` does not change it. -/
#check (@_root_.ProbabilityTheory.secondMomentMatrix_transpose :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v}
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n},
    Matrix.transpose (_root_.ProbabilityTheory.secondMomentMatrix μ X) =
      _root_.ProbabilityTheory.secondMomentMatrix μ X)

end ProbabilityTheory
