/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.SecondMomentMatrix.Basic

/-!
# The cross-correlation matrix

The scoped notation `Γ[X, Z; μ]` denotes the rectangular matrix of uncentered coordinate
product integrals for two real random vectors.
-/

public section

namespace ProbabilityTheory

universe u v w

/-- Scoped notation for the cross-correlation matrix `Γ[X, Z; μ]` from Definition 4.27. -/
scoped notation "Γ[" X ", " Z "; " μ "]" => _root_.ProbabilityTheory.crossCorrelationMatrix μ X Z

/- vogel | Chap04.Definition_4_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_27.CrossCorrelation
The cross-correlation matrix `Γ[X, Z; μ]` of real random vectors `X` and `Z` is the textbook
object `ΓXZ`, the rectangular matrix with entries `E (X_i * Z_j)`.
-/
#check (@_root_.ProbabilityTheory.crossCorrelationMatrix :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w},
    MeasureTheory.Measure Ω → (Ω → EuclideanSpace ℝ n) → (Ω → EuclideanSpace ℝ m) →
      Matrix n m ℝ)

/- The entries of `Γ[X, Z; μ]` are `∫ ω, X ω i * Z ω j ∂μ`. -/
#check (@_root_.ProbabilityTheory.crossCorrelationMatrix_apply :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w}
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m),
    _root_.ProbabilityTheory.crossCorrelationMatrix μ X Z i j = ∫ ω, X ω i * Z ω j ∂μ)

/- Swapping the random vectors transposes `Γ[X, Z; μ]`. -/
#check (@_root_.ProbabilityTheory.crossCorrelationMatrix_transpose :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w}
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m},
    _root_.ProbabilityTheory.crossCorrelationMatrix μ Z X =
      Matrix.transpose (_root_.ProbabilityTheory.crossCorrelationMatrix μ X Z))

/- The square self-case identifies `Γ[X, X; μ]` with `Γ[X; μ]`. -/
#check (@_root_.ProbabilityTheory.crossCorrelationMatrix_self :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v}
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n},
    _root_.ProbabilityTheory.crossCorrelationMatrix μ X X =
      _root_.ProbabilityTheory.secondMomentMatrix μ X)

end ProbabilityTheory
