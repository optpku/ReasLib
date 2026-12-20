/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuity and integrability of gradients

On a real Hilbert space, the inverse Riesz isometry preserves the norm and compact support
of the Fréchet derivative. The gradient of a compactly supported C¹ scalar is in L¹
for measures finite on compact sets.
-/

public section

open MeasureTheory
open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → ℝ}

/-- The gradient of a C¹ real-valued function on a real Hilbert space is continuous. -/
theorem ContDiff.continuous_gradient (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) := by
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    (hφ.continuous_fderiv (by norm_num))

/-- The gradient of a compactly supported real-valued function has compact support. -/
theorem HasCompactSupport.gradient (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) := by
  exact (hφ.fderiv ℝ).comp_left
    (g := (InnerProductSpace.toDual ℝ H).symm) (by simp)

/-- For a measure finite on compact sets, the gradient of a compactly supported C¹
real-valued function belongs to L¹. -/
theorem ContDiff.memLp_gradient [MeasurableSpace H] [OpensMeasurableSpace H]
    {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
    (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) :
    MemLp (gradient φ) 1 μ :=
  hφ.continuous_gradient.memLp_of_hasCompactSupport hcompact.gradient

/-- The gradient and Fréchet derivative have pointwise equal norms by the Riesz isometry,
so their norm integrals agree for every measure. -/
theorem MeasureTheory.integral_norm_gradient_eq_integral_norm_fderiv
    [MeasurableSpace H] {μ : Measure H} :
    ∫ x, ‖gradient φ x‖ ∂μ = ∫ x, ‖fderiv ℝ φ x‖ ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (InnerProductSpace.toDual ℝ H).symm.norm_map (fderiv ℝ φ x)
