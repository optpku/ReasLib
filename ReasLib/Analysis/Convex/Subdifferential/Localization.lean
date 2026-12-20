/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.PointwiseGrowth
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Subgradient localization in inner-product spaces

The localization measure is the signed projection of the displacement from a reference
point onto the normalized subgradient direction. It is zero when the chosen direction
vanishes. The supporting inequality bounds the objective gap by the pointwise growth
on the ball about the reference point with this radius. For a function Lipschitz on a
ball about the reference point, the module also bounds the gap by the Lipschitz
constant times the nonnegative part of the measure when that radius fits in the ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

@[expose] public section

noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : V → ℝ} {g : V → V}

/-- The localization measure `v_f(xBar; x)` for a vector field `g` on a real inner product
space is the signed projection of `x - xBar` onto the normalized direction of `g x`. It is
zero when `g x = 0`. -/
def subgradientLocalizationMeasure (g : V → V) (xBar x : V) : ℝ := by
  classical
  exact if g x = 0 then 0 else inner ℝ (g x) (x - xBar) / ‖g x‖

/-- The localization measure vanishes whenever the chosen subgradient at `x` is `0`. -/
-- Proof sketch: unfold `subgradientLocalizationMeasure` and simplify the defining `if` by the
-- assumption `g x = 0`.
theorem subgradientLocalizationMeasure_eq_zero_of_eq_zero
    {xBar x : V} (hg : g x = 0) :
    subgradientLocalizationMeasure g xBar x = 0 := by
  classical
  simp [subgradientLocalizationMeasure, hg]

/-- For a nonzero chosen subgradient, the localization measure is the normalized inner product
`⟪g x, x - xBar⟫ / ‖g x‖`. -/
-- Proof sketch: unfold `subgradientLocalizationMeasure`; the defining `if` reduces to its
-- nonzero branch under the hypothesis `g x ≠ 0`.
theorem subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero
    {xBar x : V} (hg : g x ≠ 0) :
    subgradientLocalizationMeasure g xBar x = inner ℝ (g x) (x - xBar) / ‖g x‖ := by
  classical
  simp [subgradientLocalizationMeasure, hg]

/-- If `g x` is a subgradient at `x` and `xBar` does not have larger function value than `x`,
then the localization measure relative to `xBar` is nonnegative. -/
theorem subgradientLocalizationMeasure_nonneg_of_isSubgradientAt
    {xBar x : V}
    (hgx : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x))
    (hfx : f xBar ≤ f x) :
    0 ≤ subgradientLocalizationMeasure g xBar x := by
  classical
  by_cases hzero : g x = 0
  · simp [subgradientLocalizationMeasure, hzero]
  · rw [subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero hzero]
    exact
      div_nonneg
        (hgx.nonneg_inner_sub_of_le (by exact_mod_cast hfx))
        (norm_nonneg _)

/-- If `g x` is a subgradient of `f` at `x`, the increment `f x - f xBar` is bounded by
the inner product of `g x` with `x - xBar`. -/
theorem subgradient_gap_le_inner_sub
    {xBar x : V}
    (hgx : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x)) :
    f x - f xBar ≤ inner ℝ (g x) (x - xBar) := by
  -- Evaluate the real-valued subgradient inequality at the comparison point `xBar`.
  have hgx' : ∀ y : V, f y ≥ f x + inner ℝ (g x) (y - x) :=
    IsSubgradientAt.coe_real_iff.mp hgx
  have hbar : f x + inner ℝ (g x) (xBar - x) ≤ f xBar := by
    linarith [hgx' xBar]
  -- Rewrite the pairing against `xBar - x` as the negative of the pairing against `x - xBar`.
  have hinner : inner ℝ (g x) (xBar - x) = -inner ℝ (g x) (x - xBar) := by
    rw [← neg_sub x xBar, inner_neg_right]
  linarith

/-- The growth function is nonnegative at every nonnegative radius
because `xBar` itself contributes the increment `0` to the defining supremum. -/
theorem pointwiseGrowthFunction_nonneg_of_nonneg_radius
    {xBar : V} {t : ℝ} (ht : 0 ≤ t) :
    ((0 : ℝ) : WithTop ℝ) ≤ pointwiseGrowthFunction f xBar t := by
  simpa only [sub_self] using
    sub_le_pointwiseGrowthFunction_of_mem_closedBall (f := f) (Metric.mem_closedBall_self ht)

/-- If the chosen subgradient at `x` is nonzero and the localization measure is nonnegative,
the closed ball about `xBar` with that radius contains a point of value at least `f x`. -/
theorem exists_localization_contact_point
    {xBar x : V}
    (hgx : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x))
    (hgz : g x ≠ 0)
    (hv : 0 ≤ subgradientLocalizationMeasure g xBar x) :
    ∃ yBar : V, yBar ∈ Metric.closedBall xBar (subgradientLocalizationMeasure g xBar x) ∧ f x ≤ f yBar := by
  let yBar : V := xBar + (subgradientLocalizationMeasure g xBar x / ‖g x‖) • g x
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgz
  have hloc :
      subgradientLocalizationMeasure g xBar x = inner ℝ (g x) (x - xBar) / ‖g x‖ :=
    subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero hgz
  -- The chosen point is exactly at distance `subgradientLocalizationMeasure g xBar x` from `xBar`.
  have hyBall : yBar ∈ Metric.closedBall xBar (subgradientLocalizationMeasure g xBar x) := by
    rw [Metric.mem_closedBall]
    have hdist :
        dist yBar xBar = subgradientLocalizationMeasure g xBar x := by
      have hshift :
          ‖(subgradientLocalizationMeasure g xBar x / ‖g x‖) • g x‖ = subgradientLocalizationMeasure g xBar x := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hv (norm_nonneg _))]
        exact div_mul_cancel₀ _ hnorm_pos.ne'
      simpa [yBar, dist_eq_norm] using hshift
    exact le_of_eq hdist
  -- The ray point makes the pairing with `g x` vanish, so the subgradient inequality gives
  -- `f x ≤ f yBar`.
  have hy_inner : inner ℝ (g x) (yBar - x) = 0 := by
    have hscale :
        inner ℝ (g x) ((subgradientLocalizationMeasure g xBar x / ‖g x‖) • g x) =
          subgradientLocalizationMeasure g xBar x * ‖g x‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hnorm_pos.ne']
    calc
      inner ℝ (g x) (yBar - x)
          = inner ℝ (g x) (xBar - x) +
              inner ℝ (g x) ((subgradientLocalizationMeasure g xBar x / ‖g x‖) • g x) := by
            rw [show yBar - x = (xBar - x) +
                (subgradientLocalizationMeasure g xBar x / ‖g x‖) • g x by
              exact add_sub_right_comm _ _ _]
            rw [inner_add_right]
      _ = inner ℝ (g x) (xBar - x) + inner ℝ (g x) (x - xBar) := by
            rw [hscale, hloc, div_mul_cancel₀ _ hnorm_pos.ne']
      _ = 0 := by
            rw [← neg_sub x xBar, inner_neg_right, neg_add_cancel]
  have hgx' : ∀ y : V, f y ≥ f x + inner ℝ (g x) (y - x) :=
    IsSubgradientAt.coe_real_iff.mp hgx
  have hvalue : f x ≤ f yBar := by
    linarith [hgx' yBar, hy_inner]
  exact ⟨yBar, hyBall, hvalue⟩

/-- If `g x` is a subgradient of `f` at `x`, the increment `f x - f xBar` is bounded by
the pointwise growth function about `xBar` at the signed localization radius determined by `g x`. -/
-- Proof sketch: if `g x = 0`, the subgradient inequality at `x` already gives `f x ≤ f xBar`.
-- Otherwise split on the sign of `⟪g x, x - xBar⟫`. In the negative case one again gets
-- `f x ≤ f xBar`, and the radius is negative so the growth function is `0`. In the nonnegative
-- case, set `yBar = xBar + v_f(xBar; x) • (g x / ‖g x‖)`, check that `⟪g x, yBar - x⟫ = 0`,
-- deduce `f yBar ≥ f x` from the subgradient inequality at `x`, and then bound
-- `f yBar - f xBar` by the defining supremum of the growth function at radius `v_f(xBar; x)`.
theorem sub_le_pointwiseGrowthFunction_of_localizationMeasure
    (xBar x : V)
    (hgx : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x)) :
    ((f x - f xBar : ℝ) : WithTop ℝ) ≤
      pointwiseGrowthFunction f xBar (subgradientLocalizationMeasure g xBar x) := by
  by_cases hzero : g x = 0
  · -- If the chosen subgradient vanishes, the subgradient gap is already nonpositive.
    rw [subgradientLocalizationMeasure_eq_zero_of_eq_zero (g := g) (xBar := xBar) hzero]
    have hgap : f x - f xBar ≤ 0 := by
      simpa [hzero] using subgradient_gap_le_inner_sub (f := f) (g := g) (xBar := xBar) hgx
    exact
      le_trans
        (by exact_mod_cast hgap)
        (pointwiseGrowthFunction_nonneg_of_nonneg_radius (f := f) (xBar := xBar) (t := 0) le_rfl)
  by_cases hv_nonneg : 0 ≤ subgradientLocalizationMeasure g xBar x
  · -- In the source's geometric branch, the ray point gives a witness for the defining supremum.
    obtain ⟨yBar, hyBall, hxyBar⟩ :=
      exists_localization_contact_point (f := f) (g := g) (xBar := xBar) hgx hzero hv_nonneg
    have hgap : f x - f xBar ≤ f yBar - f xBar := by
      linarith
    exact le_trans (by exact_mod_cast hgap)
      (sub_le_pointwiseGrowthFunction_of_mem_closedBall (f := f) hyBall)
  · -- A negative localization measure forces `f x < f xBar`, so the growth bound is trivial.
    have hv_neg : subgradientLocalizationMeasure g xBar x < 0 := lt_of_not_ge hv_nonneg
    have hlt : f x < f xBar := by
      by_contra hfx
      exact hv_nonneg <|
        subgradientLocalizationMeasure_nonneg_of_isSubgradientAt
          (f := f) (g := g) hgx (le_of_not_gt hfx)
    have hgap : f x - f xBar ≤ 0 := by
      linarith
    rw [pointwiseGrowthFunction_eq_zero_of_neg (f := f) (xBar := xBar) hv_neg]
    exact by exact_mod_cast hgap

/-- If `f` is Lipschitz on the closed ball `Metric.closedBall xBar R` with constant `M`, then the
increment `f x - f xBar` is bounded by `M` times the positive part of the localization measure
whenever `g x` is a subgradient at `x` and that measure is at most `R`. -/
-- For zero subgradient or negative localization the gap is nonpositive. Otherwise the contact
-- point lies in the larger ball, where its distance from the center controls its increment.
theorem sub_le_lipschitz_mul_max_localizationMeasure
    {R : ℝ} {M : NNReal} (xBar x : V)
    (hgx : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x))
    (hLip : LipschitzOnWith M f (Metric.closedBall xBar R))
    (hv : subgradientLocalizationMeasure g xBar x ≤ R) :
    f x - f xBar ≤ (M : ℝ) * max (subgradientLocalizationMeasure g xBar x) 0 := by
  by_cases hzero : g x = 0
  · -- With a zero chosen subgradient, the localization measure is zero and the gap is nonpositive.
    rw [subgradientLocalizationMeasure_eq_zero_of_eq_zero (g := g) (xBar := xBar) hzero]
    have hgap : f x - f xBar ≤ 0 := by
      simpa [hzero] using subgradient_gap_le_inner_sub (f := f) (g := g) (xBar := xBar) hgx
    simpa using hgap
  by_cases hv_nonneg : 0 ≤ subgradientLocalizationMeasure g xBar x
  · -- Reuse the source's contact point and then apply the Lipschitz estimate on the larger ball.
    obtain ⟨yBar, hyBall, hxyBar⟩ :=
      exists_localization_contact_point (f := f) (g := g) (xBar := xBar) hgx hzero hv_nonneg
    have hxBarR : xBar ∈ Metric.closedBall xBar R :=
      Metric.mem_closedBall_self (le_trans hv_nonneg hv)
    have hyR : yBar ∈ Metric.closedBall xBar R :=
      Metric.closedBall_subset_closedBall hv hyBall
    have hdist_le : dist yBar xBar ≤ subgradientLocalizationMeasure g xBar x := by
      simpa [Metric.mem_closedBall] using hyBall
    have hyLip : f yBar - f xBar ≤ (M : ℝ) * subgradientLocalizationMeasure g xBar x := by
      have hbound : f yBar ≤ f xBar + M * dist yBar xBar := hLip.le_add_mul hyR hxBarR
      have hmul := mul_le_mul_of_nonneg_left hdist_le M.coe_nonneg
      linarith
    have hgap : f x - f xBar ≤ f yBar - f xBar := by
      linarith
    rw [max_eq_left hv_nonneg]
    exact le_trans hgap hyLip
  · -- A negative localization measure again forces a nonpositive gap, while the positive part is `0`.
    have hlt : f x < f xBar := by
      by_contra hfx
      exact hv_nonneg <|
        subgradientLocalizationMeasure_nonneg_of_isSubgradientAt
          (f := f) (g := g) hgx (le_of_not_gt hfx)
    have hgap : f x - f xBar ≤ 0 := by
      linarith
    rw [max_eq_right (le_of_not_ge hv_nonneg)]
    simpa using hgap

end
