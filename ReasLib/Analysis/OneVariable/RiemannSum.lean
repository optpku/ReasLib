module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Real.Basic

public section

namespace ReasLib.OneVariable

/-- The right-endpoint uniform-grid Riemann sum on the unit interval for a
positive grid count `N`. -/
noncomputable def rightEndpointUniformGridRiemannSum (f : ℝ → ℝ) (N : ℕ+) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range (N : ℕ), f ((i + 1 : ℝ) / N)

/-- Unfolding formula for the right-endpoint uniform-grid Riemann sum. -/
theorem rightEndpointUniformGridRiemannSum_def (f : ℝ → ℝ) (N : ℕ+) :
    rightEndpointUniformGridRiemannSum f N =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range (N : ℕ), f ((i + 1 : ℝ) / N) := by
  simp [rightEndpointUniformGridRiemannSum]

open MeasureTheory
open scoped Interval

/-- For `a ≤ b` and a function continuous on `[a,b]` with integrable derivative on the cell,
the right-endpoint rectangle error is bounded by the cell width times the integral of the derivative norm. -/
lemma rightEndpointCellError_le_mul_integral_norm_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ‖(b - a) * f b - ∫ x in a..b, f x‖ ≤ (b - a) * ∫ x in a..b, ‖f' x‖ := by
  -- Rewrite the cell defect as an integral of the endpoint displacement, then bound that
  -- displacement uniformly on the whole cell by the total derivative mass on `[a, b]`.
  have hfInt : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hconstInt : IntervalIntegrable (fun _ : ℝ ↦ f b) volume a b := by simp
  have hnormInt : IntervalIntegrable (fun x ↦ ‖f' x‖) volume a b := hint.norm
  have hpoint :
      ∀ x ∈ Set.Ioc a b, ‖f b - f x‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    intro x hx
    have hax : a ≤ x := hx.1.le
    have hxb : x ≤ b := hx.2
    have hcontTail : ContinuousOn f (Set.Icc x b) := hcont.mono (Set.Icc_subset_Icc hax le_rfl)
    have hderivTail : DifferentiableOn ℝ f (Set.Ioo x b) := by
      intro t ht
      exact (hderiv t ⟨lt_of_le_of_lt hax ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    have hnormIntTail : IntervalIntegrable (fun t ↦ ‖f' t‖) volume x b := by
      refine hnormInt.mono_set ?_
      rw [Set.uIcc_of_le hxb, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc hax le_rfl
    have hnormIntLeft : IntervalIntegrable (fun t ↦ ‖f' t‖) volume a x := by
      refine hnormInt.mono_set ?_
      rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl hxb
    have hdisp :
        ‖f b - f x‖ ≤ ∫ t in x..b, ‖f' t‖ := by
      refine norm_sub_le_integral_of_norm_deriv_le_of_le hxb hcontTail hderivTail ?_ hnormIntTail
      refine Filter.Eventually.of_forall ?_
      intro t ht
      simp [(hderiv t ⟨lt_of_le_of_lt hax ht.1, ht.2⟩).deriv]
    have htail_le :
        ∫ t in x..b, ‖f' t‖ ≤ ∫ t in a..b, ‖f' t‖ := by
      have hsplit :
          (∫ t in a..x, ‖f' t‖) + ∫ t in x..b, ‖f' t‖ = ∫ t in a..b, ‖f' t‖ := by
        simpa using intervalIntegral.integral_add_adjacent_intervals hnormIntLeft hnormIntTail
      have hleft_nonneg : 0 ≤ ∫ t in a..x, ‖f' t‖ := by
        exact intervalIntegral.integral_nonneg hax (fun t _ ↦ norm_nonneg _)
      linarith
    exact hdisp.trans htail_le
  have hdefect :
      (b - a) * f b - ∫ x in a..b, f x = ∫ x in a..b, (f b - f x) := by
    -- Pull the constant sample term inside the cell integral.
    rw [intervalIntegral.integral_sub hconstInt hfInt, intervalIntegral.integral_const, smul_eq_mul]
  have hnormBound :
      ‖∫ x in a..b, (f b - f x)‖ ≤ ∫ x in a..b, ∫ t in a..b, ‖f' t‖ := by
    have hconstBound :
        IntervalIntegrable (fun _ : ℝ ↦ ∫ t in a..b, ‖f' t‖) volume a b := by
      simp
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hconstBound
    refine Filter.Eventually.of_forall ?_
    intro x hx
    simpa using hpoint x hx
  rw [hdefect]
  calc
    ‖∫ x in a..b, (f b - f x)‖ ≤ ∫ x in a..b, ∫ t in a..b, ‖f' t‖ := hnormBound
    _ = (b - a) * ∫ x in a..b, ‖f' x‖ := by rw [intervalIntegral.integral_const, smul_eq_mul]

end ReasLib.OneVariable

end
