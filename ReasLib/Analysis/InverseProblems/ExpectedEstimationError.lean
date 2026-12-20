/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError

/-!
# Expected squared estimation error

For a forward operator, a reconstruction operator, and a fixed true input,
the expected squared estimation error is the integral of the squared
reconstruction error over noise realizations. The definition accepts an
explicit noise map and a measure on its sample space.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace FilterRegularization

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The expected squared estimation error is the Bochner integral of
`‖estimationError R K fTrue (η ω)‖ ^ 2` against the measure `μ`. -/
@[expose]
def expectedSqEstimationError (μ : MeasureTheory.Measure Ω)
    (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (η : Ω → F) : ℝ :=
  ∫ ω, ‖estimationError R K fTrue (η ω)‖ ^ 2 ∂μ

/-- The expected squared estimation error equals the integral of the squared norm
of the estimation error against `μ`. -/
theorem expectedSqEstimationError_def (μ : MeasureTheory.Measure Ω)
    (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (η : Ω → F) :
    expectedSqEstimationError μ R K fTrue η =
      ∫ ω, ‖estimationError R K fTrue (η ω)‖ ^ 2 ∂μ := by
  rfl

end

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- For a probability measure and square-integrable noise `η` with zero Bochner mean,
the cross term vanishes. The expected squared estimation error is the squared bias
plus the expected squared norm of the reconstructed noise `R (η ω)`. -/
theorem expectedSqEstimationError_eq_bias_add_noise_of_mean_zero
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : H →L[ℝ] F) (R : F →L[ℝ] H)
    (fTrue : H) {η : Ω → F} (hη : MemLp η 2 μ) (hmean : ∫ ω, η ω ∂μ = 0) :
    expectedSqEstimationError μ R K fTrue η =
      ‖R (K fTrue) - fTrue‖ ^ 2 + ∫ ω, ‖R (η ω)‖ ^ 2 ∂μ := by
  let b := R (K fTrue) - fTrue
  have hLp : MemLp (fun ω ↦ R (η ω)) 2 μ := hη.continuousLinearMap_comp R
  have hi := hLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hsq := hLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hcross : Integrable (fun ω ↦ 2 * inner ℝ b (R (η ω))) μ :=
    (hi.const_inner b).const_mul 2
  have hzero : ∫ ω, 2 * inner ℝ b (R (η ω)) ∂μ = 0 := by
    rw [integral_const_mul, integral_inner hi, R.integral_comp_comm
      (hη.integrable (by norm_num : (1 : ENNReal) ≤ 2)), hmean]
    simp
  have heq : (fun ω ↦ ‖estimationError R K fTrue (η ω)‖ ^ 2) =
      fun ω ↦ (‖b‖ ^ 2 + 2 * inner ℝ b (R (η ω))) + ‖R (η ω)‖ ^ 2 := by
    funext ω
    rw [estimationError_def, map_add]
    have h : R (K fTrue) + R (η ω) - fTrue = b + R (η ω) := by dsimp [b]; abel
    rw [h, norm_add_sq_real]
  rw [expectedSqEstimationError_def, heq,
    integral_add (f := fun ω ↦ ‖b‖ ^ 2 + 2 * inner ℝ b (R (η ω)))
      (g := fun ω ↦ ‖R (η ω)‖ ^ 2) ((integrable_const _).add hcross) hsq,
    integral_add (f := fun _ : Ω ↦ ‖b‖ ^ 2) (g := fun ω ↦ 2 * inner ℝ b (R (η ω)))
      (integrable_const _) hcross, hzero]
  simp [b]

end FilterRegularization
