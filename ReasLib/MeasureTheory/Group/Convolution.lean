/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Lower integral formulas for additive convolution

On an additive commutative group, the convolution of extended nonnegative functions
at x integrates the product of the first function at y and the second at x − y.
For measures on an additive monoid with measurable addition and an s-finite inner
measure, the convolution mass of a measurable set is the iterated lower integral
of the indicator that the sum belongs to the set.
-/

public section

namespace MeasureTheory

open scoped ENNReal

/-- On an additive commutative group, the additive convolution of two `ENNReal`-valued
functions at `x` is the lower integral of `y ↦ f y * g (x - y)` with respect to `μ`. -/
theorem lconvolution_apply_sub {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (f g : G → ENNReal) (x : G) :
    (f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (x - y) ∂μ := by
  rw [lconvolution_def]
  simp only [sub_eq_add_neg, add_comm x]

namespace Measure

/-- With measurable addition and an s-finite inner measure `ν`, the additive convolution
assigns a measurable set `s` the iterated lower integral of its unit indicator at `u + v`,
integrating first against `ν` and then against `μ`. -/
theorem conv_apply_eq_lintegral_indicator {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] (s : Set M) (hs : MeasurableSet s) :
    (μ ∗ ν) s = ∫⁻ u, ∫⁻ v, s.indicator (fun _ ↦ (1 : ENNReal)) (u + v) ∂ν ∂μ := by
  let φ : M → ENNReal := s.indicator (fun _ ↦ (1 : ENNReal))
  calc
    (μ ∗ ν) s = ∫⁻ z, φ z ∂(μ ∗ ν) := (lintegral_indicator_one hs).symm
    _ = ∫⁻ u, ∫⁻ v, φ (u + v) ∂ν ∂μ :=
      lintegral_conv (measurable_const.indicator hs)

end Measure

end MeasureTheory
