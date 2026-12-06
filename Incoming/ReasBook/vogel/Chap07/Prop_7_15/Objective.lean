/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
# Admissible TSVD indices and expected squared estimation error

The admissible truncation indices at data size `n` are the natural numbers
from `0` to `n`. The estimation objective gives the expected squared
reconstruction error at each data size and truncation index.
-/

open scoped TsvdEstimation.Notation

#check (_root_.TsvdEstimation.admissibleIndexSet : ℕ → Set ℕ)

#check (_root_.TsvdEstimation.mem_admissibleIndexSet_iff :
  ∀ (n m : ℕ), m ∈ 𝒵(n) ↔ m ∈ Set.Icc 0 n)

universe u v w

section EstimationObjective

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

#check (_root_.TsvdEstimation.expectedSqErrorObjective :
  (μ : MeasureTheory.Measure Ω) → (K : ℕ → H →L[ℝ] F) →
    (R : ℕ → ℕ → F →L[ℝ] H) → (fTrue : H) → (η : ℕ → Ω → F) → ℕ → ℕ → ℝ)

/- vogel | Chap07.Prop_7_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_15.Objective -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_apply :
  ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n m : ℕ),
    _root_.TsvdEstimation.expectedSqErrorObjective μ K R fTrue η n m =
      _root_.FilterRegularization.expectedSqEstimationError μ (R n m) (K n) fTrue (η n))

end EstimationObjective
