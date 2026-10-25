/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace MeasureTheory.L2

/-- The square of the norm of a complex-valued L² function equals the integral
of its pointwise squared norm. -/
theorem norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (g : MeasureTheory.Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hinner :=
    congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) g g)
  rw [← integral_re] at hinner
  · simpa only [← norm_sq_eq_re_inner] using hinner
  · exact MeasureTheory.L2.integrable_inner g g

end MeasureTheory.L2

end
