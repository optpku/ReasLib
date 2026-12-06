/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.LinearModelEstimation

public section

open scoped ProbabilityTheory

namespace ProbabilityTheory

export LinearModel (blueAdmissibleSet mem_blueAdmissibleSet_iff IsBestLinearUnbiasedEstimator)

end ProbabilityTheory

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]

#check (_root_.ProbabilityTheory.blueObjective :
  MeasureTheory.Measure Ω → EuclideanSpace ℝ n → (Ω → EuclideanSpace ℝ n) → ℝ)

#check (_root_.ProbabilityTheory.blueObjective_def :
  ∀ (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n) (Xhat : Ω → EuclideanSpace ℝ n),
    ProbabilityTheory.blueObjective μ x Xhat = μ[fun ω ↦ ‖Xhat ω - x‖ ^ 2])

variable [DecidableEq n]
variable {m : Type w} [Fintype m] [DecidableEq m]

#check (_root_.ProbabilityTheory.LinearModel.blueAdmissibleSet :
  Matrix m n ℝ → MeasureTheory.Measure Ω → EuclideanSpace ℝ n →
    (Ω → EuclideanSpace ℝ m) → Set (Ω → EuclideanSpace ℝ n))

#check (_root_.ProbabilityTheory.LinearModel.mem_blueAdmissibleSet_iff :
  ∀ (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n),
    Xhat ∈ ProbabilityTheory.LinearModel.blueAdmissibleSet K μ x Z ↔
      (∃ B : Matrix n m ℝ, Xhat = ProbabilityTheory.linearEstimator B Z ∧ B * K = 1) ∧
        μ[Xhat] = x ∧ MeasureTheory.MemLp Xhat 2 μ)

/- vogel | Chap04.Definition_4_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_31.BestLinearUnbiased
A best linear unbiased estimator belongs to the design-constrained admissible class and
minimizes expected squared Euclidean error over that class.
-/
#check (_root_.ProbabilityTheory.LinearModel.IsBestLinearUnbiasedEstimator :
  Matrix m n ℝ → MeasureTheory.Measure Ω → EuclideanSpace ℝ n →
    (Ω → EuclideanSpace ℝ m) → (Ω → EuclideanSpace ℝ n) → Prop)

#check (_root_.ProbabilityTheory.LinearModel.isBestLinearUnbiasedEstimator_iff :
  ∀ (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n),
    ProbabilityTheory.LinearModel.IsBestLinearUnbiasedEstimator K μ x Z Xhat ↔
      Xhat ∈ ProbabilityTheory.LinearModel.blueAdmissibleSet K μ x Z ∧
        IsMinOn (ProbabilityTheory.blueObjective μ x)
          (ProbabilityTheory.LinearModel.blueAdmissibleSet K μ x Z) Xhat)

#check (_root_.ProbabilityTheory.LinearModel.IsBestLinearUnbiasedEstimator.ofMemOptimal :
  ∀ (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n),
    Xhat ∈ ProbabilityTheory.LinearModel.blueAdmissibleSet K μ x Z →
      IsMinOn (ProbabilityTheory.blueObjective μ x)
        (ProbabilityTheory.LinearModel.blueAdmissibleSet K μ x Z) Xhat →
      ProbabilityTheory.LinearModel.IsBestLinearUnbiasedEstimator K μ x Z Xhat)
