/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.LinearEstimation

universe u v w

variable {Ω : Type u} {n : Type v} {m : Type w} [Fintype m] [DecidableEq m]

/- vogel | Chap04.Definition_4_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_31.LinearEstimator
The estimator obtained by applying the coefficient matrix `B` to the observed random vector `Z`.
-/
#check (_root_.ProbabilityTheory.linearEstimator :
  Matrix n m ℝ → (Ω → EuclideanSpace ℝ m) → Ω → EuclideanSpace ℝ n)

/- The defining formula for `linearEstimator`. -/
#check (_root_.ProbabilityTheory.linearEstimator_apply :
  ∀ (B : Matrix n m ℝ) (Z : Ω → EuclideanSpace ℝ m) (ω : Ω),
    ProbabilityTheory.linearEstimator B Z ω = B.toEuclideanLin (Z ω))
