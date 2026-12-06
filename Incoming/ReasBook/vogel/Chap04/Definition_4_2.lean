/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.DiscreteLaw

/-!
# Point probabilities of a discrete real random variable

The point probabilities of a real-valued function with a discrete law sum to one.
-/

universe u

/- vogel | Chap04.Definition_4_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_2 -/
#check (_root_.ProbabilityTheory.HasDiscreteLaw.hasSum_measure_fiber :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ},
    ProbabilityTheory.HasDiscreteLaw μ X → HasSum (fun x : ℝ ↦ μ {ω | X ω = x}) 1)
