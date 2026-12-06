/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError

/-!
# Predictive risk for truncated singular value decomposition

The expected predictive risk integrates the squared norm of the forward image of
the reconstruction error divided by the data size, for each truncation index.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At data size `n` and truncation index `m`, the expected predictive risk is the
Bochner integral against `μ` of the squared norm of the forward image under `K n`
of the reconstruction error for `R n m`, `fTrue`, and noise `η n`, divided inside
the integrand by `n`. -/
@[expose] def expectedPredictiveRiskObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) : ℕ → ℕ → ℝ :=
  fun n m ↦
    ∫ ω, ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 / (n : ℝ) ∂μ

/-- The expected predictive-risk objective evaluated at `n` and `m` equals the
integral against `μ` of the squared forward reconstruction error divided by
the data size `n` inside the integrand. -/
@[simp] theorem expectedPredictiveRiskObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n m : ℕ) :
    expectedPredictiveRiskObjective μ K R fTrue η n m =
      ∫ ω,
        ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 /
          (n : ℝ) ∂μ := by
  rfl

end

end TsvdEstimation
