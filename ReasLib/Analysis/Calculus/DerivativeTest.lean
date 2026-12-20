/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import ReasLib.Analysis.Real.Interval

/-!
# The second derivative test for a strict local minimum

A twice continuously differentiable real function on an open interval
has a strict local minimum at any point of the interval where its first
derivative vanishes and its second derivative is positive. The theorem
gives a positive radius within which every other point of the interval
has a strictly larger function value.
-/

@[expose] public section

open Set SignType

/-- A twice continuously differentiable real function on an open interval has a strict
relative minimum at any interior point where its first derivative vanishes and its second
derivative is positive. -/
theorem second_derivative_test {f : ℝ → ℝ} {a b x0 : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hderiv_zero : deriv f x0 = 0) (hpos : deriv (deriv f) x0 > 0) :
    ∃ ε > 0, ∀ {x}, x ∈ Set.Ioo a b → x ≠ x0 → |x - x0| < ε → f x0 < f x := by
  classical
  obtain ⟨hx0_left, hx0_right⟩ := hx0
  have hcont_on : ContinuousOn f (Set.Ioo a b) := hcont.continuousOn
  have hdiff_on : DifferentiableOn ℝ f (Set.Ioo a b) :=
    hcont.differentiableOn (by decide)
  have hsign :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => deriv f y)
      (x₀ := x0) (hf := hpos) (hx := hderiv_zero)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := (Metric.eventually_nhds_iff).1 hsign
  set ε₀ := min (x0 - a) (b - x0) with hε₀_def
  have hε₀_pos : 0 < ε₀ := by
    have h₁ : 0 < x0 - a := sub_pos.mpr hx0_left
    have h₂ : 0 < b - x0 := sub_pos.mpr hx0_right
    simpa [ε₀, hε₀_def] using lt_min h₁ h₂
  refine ⟨min ε₀ ε₁, lt_min hε₀_pos hε₁_pos, ?_⟩
  intro x hx_mem hx_ne hx_lt
  have hx_abs₀ : |x - x0| < ε₀ := lt_of_lt_of_le hx_lt (min_le_left _ _)
  have hx_abs₁ : |x - x0| < ε₁ := lt_of_lt_of_le hx_lt (min_le_right _ _)
  have hinterval_subset :
      Set.Icc (min x x0) (max x x0) ⊆ Set.Ioo a b :=
    interval_subset_Ioo_of_abs_sub_lt ⟨hx0_left, hx0_right⟩ hx_abs₀
  have hcont_interval :
      ContinuousOn f (Set.Icc (min x x0) (max x x0)) :=
    hcont_on.mono hinterval_subset
  have hdiff_interval :
      DifferentiableOn ℝ f (Set.Ioo (min x x0) (max x x0)) :=
    hdiff_on.mono <| subset_trans Set.Ioo_subset_Icc_self hinterval_subset
  have hx_cases := lt_or_gt_of_ne hx_ne
  cases hx_cases with
  | inl hx_lt' =>
      have hx_le : x ≤ x0 := le_of_lt hx_lt'
      have hmin : min x x0 = x := min_eq_left hx_le
      have hmax : max x x0 = x0 := max_eq_right hx_le
      have hcont' : ContinuousOn f (Set.Icc x x0) := by
        simpa [hmin, hmax] using hcont_interval
      have hdiff' : DifferentiableOn ℝ f (Set.Ioo x x0) := by
        simpa [hmin, hmax] using hdiff_interval
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_deriv_eq_slope (f := f) hx_lt' hcont' hdiff'
      have hc_Icc : c ∈ Set.Icc (min x x0) (max x x0) := by
        have : c ∈ Set.Icc x x0 := ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
        simpa [hmin, hmax] using this
      have hc_abs_le : |c - x0| ≤ |x - x0| := by
        exact Set.abs_sub_left_of_mem_uIcc
          (by simpa [Set.uIcc, min_comm, max_comm] using hc_Icc)
      have hc_abs_lt : |c - x0| < ε₁ := lt_of_le_of_lt hc_abs_le hx_abs₁
      have hsign_eq := hε₁ (by simpa [Real.dist_eq] using hc_abs_lt)
      have hxsign : sign (c - x0) = -1 :=
        sign_eq_neg_one_iff.mpr <| by linarith [hc_mem.2]
      have hderiv_neg : deriv f c < 0 := by
        have : sign (deriv f c) = -1 := by simpa [hxsign] using hsign_eq
        exact sign_eq_neg_one_iff.mp this
      have hx_neg : x - x0 < 0 := sub_lt_zero.mpr hx_lt'
      have hx0x_ne : x0 - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx_lt').symm
      have hc_mul' :
          deriv f c * (x0 - x) = f x0 - f x :=
        (eq_div_iff_mul_eq hx0x_ne).mp hc_eq
      have hx_neg_eq : x - x0 = -(x0 - x) :=
        (neg_sub x0 x).symm
      have hf_neg : f x - f x0 = -(f x0 - f x) :=
        (neg_sub (f x0) (f x)).symm
      have hx_neg_mul :
          (x - x0) * deriv f c = (-(x0 - x)) * deriv f c :=
        congrArg (fun t : ℝ => t * deriv f c) hx_neg_eq
      have hprod_eq :
          (x - x0) * deriv f c = f x - f x0 := by
        calc
          (x - x0) * deriv f c = (-(x0 - x)) * deriv f c := hx_neg_mul
          _ = -((x0 - x) * deriv f c) := by
            exact neg_mul (x0 - x) (deriv f c)
          _ = -(deriv f c * (x0 - x)) := by
            exact congrArg (fun t : ℝ => -t) (mul_comm (x0 - x) (deriv f c))
          _ = -(f x0 - f x) := by
            exact congrArg (fun t : ℝ => -t) hc_mul'
          _ = f x - f x0 := hf_neg.symm
      have hfx_pos : 0 < f x - f x0 := by
        have hprod := mul_pos_of_neg_of_neg hx_neg hderiv_neg
        simpa [hprod_eq] using hprod
      exact sub_pos.mp hfx_pos
  | inr hx_gt' =>
      have hx_ge : x0 ≤ x := le_of_lt hx_gt'
      have hmin : min x x0 = x0 := min_eq_right hx_ge
      have hmax : max x x0 = x := max_eq_left hx_ge
      have hcont' : ContinuousOn f (Set.Icc x0 x) := by
        simpa [hmin, hmax] using hcont_interval
      have hdiff' : DifferentiableOn ℝ f (Set.Ioo x0 x) := by
        simpa [hmin, hmax] using hdiff_interval
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_deriv_eq_slope (f := f) hx_gt' hcont' hdiff'
      have hc_Icc : c ∈ Set.Icc (min x x0) (max x x0) := by
        have : c ∈ Set.Icc x0 x := ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
        simpa [hmin, hmax] using this
      have hc_abs_le : |c - x0| ≤ |x - x0| := by
        exact Set.abs_sub_left_of_mem_uIcc
          (by simpa [Set.uIcc, min_comm, max_comm] using hc_Icc)
      have hc_abs_lt : |c - x0| < ε₁ := lt_of_le_of_lt hc_abs_le hx_abs₁
      have hsign_eq := hε₁ (by simpa [Real.dist_eq] using hc_abs_lt)
      have hxsign : sign (c - x0) = 1 :=
        sign_eq_one_iff.mpr <| sub_pos.mpr hc_mem.1
      have hderiv_pos' : 0 < deriv f c := by
        have : sign (deriv f c) = 1 := by simpa [hxsign] using hsign_eq
        exact sign_eq_one_iff.mp this
      have hx_pos : 0 < x - x0 := sub_pos.mpr hx_gt'
      have hx_ne' : x - x0 ≠ 0 := sub_ne_zero.mpr hx_gt'.ne'
      have hprod_eq :
          (x - x0) * deriv f c = f x - f x0 := by
        have hc_mul' :
            deriv f c * (x - x0) = f x - f x0 :=
          (eq_div_iff_mul_eq hx_ne').mp hc_eq
        simpa [mul_comm] using hc_mul'
      have hfx_pos : 0 < f x - f x0 := by
        have hprod := mul_pos hx_pos hderiv_pos'
        simpa [hprod_eq] using hprod
      exact sub_pos.mp hfx_pos
