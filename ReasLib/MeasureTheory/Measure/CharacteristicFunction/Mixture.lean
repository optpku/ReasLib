/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Characteristic functions of mixtures

The characteristic function of a weighted sum of two finite real measures
is the corresponding weighted sum of their characteristic functions when
both weights are finite. In particular, the equal-weight mixture of the
point mass at zero and the pushforward of a measure by doubling has
characteristic function `t ↦ 1 / 2 + φ(2 * t) / 2`, where `φ` is the
characteristic function of the original measure.
-/

public section

namespace MeasureTheory

/-- The measure `ν = 1/2 δ₀ + 1/2 (x ↦ 2x)_* μ`. On a measurable set `A`, it gives
`ν(A) = 1/2 δ₀(A) + 1/2 μ(A / 2)`, where `A / 2` is the preimage under doubling. -/
@[expose]
noncomputable def Measure.halfDiracAddDilation (μ : Measure ℝ) : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • μ.map (fun x ↦ (2 : ℝ) * x)

/-- The Fourier kernel `x ↦ exp (t * x * I)` is integrable against any
finite real measure. -/
private theorem integrableFourierKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ := by
  -- Proof comment: the kernel has constant norm `1`, so boundedness over a finite measure gives
  -- integrability.
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards with x
  have hnorm : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
    simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (t * x)
  exact le_of_eq hnorm

/-- The characteristic function of a weighted sum of two finite real measures with finite
weights is the same weighted sum of their characteristic functions, using real scalar
multiplication by the weights' `toReal` values. -/
theorem charFun_ennreal_smul_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (t : ℝ) :
    charFun (a • μ + b • ν) t = a.toReal • charFun μ t + b.toReal • charFun ν t := by
  simp only [charFun_apply_real]
  rw [integral_add_measure ((integrableFourierKernel μ t).smul_measure ha)
    ((integrableFourierKernel ν t).smul_measure hb), integral_smul_measure, integral_smul_measure]

/-- The characteristic function of `μ.halfDiracAddDilation` for a finite real measure `μ` is
`t ↦ 1 / 2 + (1 / 2) * φ_μ(2 t)`. -/
theorem charFun_halfDiracAddDilation (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun μ.halfDiracAddDilation t =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * charFun μ ((2 : ℝ) * t) := by
  rw [Measure.halfDiracAddDilation, charFun_ennreal_smul_add _ _ _ _ (by simp) (by simp),
    charFun_dirac, charFun_map_mul]
  simp [Complex.real_smul]

end MeasureTheory
