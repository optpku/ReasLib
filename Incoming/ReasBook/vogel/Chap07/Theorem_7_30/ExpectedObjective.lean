/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
# Expected generalized cross-validation for TSVD

The GCV admissible set restricts the TSVD truncation indices in `𝒵(n)` to
`m < n`, excluding the singular endpoint at positive data size. The expected
GCV objective divides the expected normalized squared residual by the squared
TSVD complement-trace factor `(1 - m / n)^2`.
-/

open scoped TsvdEstimation.Notation

universe u v w

#check (_root_.TsvdGcv.gcvAdmissibleIndexSet : ℕ → Set ℕ)

#check (_root_.TsvdGcv.mem_gcvAdmissibleIndexSet_iff :
  ∀ (n m : ℕ), m ∈ _root_.TsvdGcv.gcvAdmissibleIndexSet n ↔ m ∈ 𝒵(n) ∧ m < n)

#check (_root_.TsvdGcv.gcvAdmissibleIndexSet_subset_admissibleIndexSet :
  ∀ (n : ℕ), _root_.TsvdGcv.gcvAdmissibleIndexSet n ⊆ 𝒵(n))

#check (_root_.TsvdGcv.expectedObjective :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F), ℕ → ℕ → ℝ)

/- vogel | Chap07.Theorem_7_30 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_30.ExpectedObjective -/
#check (_root_.TsvdGcv.expectedObjective_apply :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n m : ℕ),
    _root_.TsvdGcv.expectedObjective μ K R fTrue η n m =
      (∫ ω, ‖K n (R n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) ∂μ) /
        (1 - (m : ℝ) / (n : ℝ)) ^ 2)
