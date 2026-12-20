/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ray parameters for split intersection cuts

For an affine ray `f + t d` starting at `0 < f < 1`, the nonnegative parameters
that keep it in `[0, 1]` end at `f / (-d)` for a negative slope and at
`(1 - f) / d` for a positive slope. A zero slope allows every nonnegative
parameter and gives a zero reciprocal coefficient for the intersection cut.
The module also computes the corresponding interval suprema in `ℝ≥0∞`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

public section

namespace IntersectionCut

/-- For an intercept in `(0, 1)`, the nonnegative parameters for which `f + t * d` stays in
`[0, 1]` form a closed interval ending at the first boundary, or all of `Set.Ici 0`
when the slope is zero. -/
theorem nonnegativeAffineUnitIntervalParameters_eq_piecewise
    (f d : ℝ)
    (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    {t : ℝ | 0 ≤ t ∧ 0 ≤ f + t * d ∧ f + t * d ≤ 1} =
      if d < 0 then
        Set.Icc 0 (f / (-d))
      else if 0 < d then
        Set.Icc 0 ((1 - f) / d)
      else
        Set.Ici 0 := by
  ext t
  by_cases hneg : d < 0
  · -- A negative slope first meets the lower endpoint of the unit interval.
    rw [ite_eq_left hneg, Set.mem_ofPred_eq, Set.mem_Icc]
    have hdpos : 0 < -d := neg_pos.mpr hneg
    constructor
    · rintro ⟨ht0, hlower, _⟩
      have hmul : t * (-d) ≤ f := by
        linarith
      exact ⟨ht0, (le_div_iff₀ hdpos).2 hmul⟩
    · rintro ⟨ht0, htbound⟩
      have hmul : t * (-d) ≤ f := (le_div_iff₀ hdpos).1 htbound
      have htd_nonpos : t * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hneg.le
      exact ⟨ht0, by linarith, by linarith [hf.2]⟩
  · by_cases hpos : 0 < d
    · -- A positive slope first meets the upper endpoint of the unit interval.
      rw [ite_eq_right hneg, ite_eq_left hpos, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨ht0, _, hupper⟩
        have hmul : t * d ≤ 1 - f := by
          linarith
        exact ⟨ht0, (le_div_iff₀ hpos).2 hmul⟩
      · rintro ⟨ht0, htbound⟩
        have hmul : t * d ≤ 1 - f := (le_div_iff₀ hpos).1 htbound
        have htd_nonneg : 0 ≤ t * d := mul_nonneg ht0 hpos.le
        exact ⟨ht0, by linarith [hf.1], by linarith⟩
    · -- With zero slope, membership is independent of the nonnegative parameter.
      have hzero : d = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      simp [hzero, hf.1.le, hf.2.le]

/-- The real reciprocal of the exit parameter from the unit interval is the absolute slope
divided by the corresponding boundary distance, and is zero for a parallel ray. -/
theorem inv_piecewiseRayParameter
    (f d : ℝ)
    (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    ((if d < 0 then
          ENNReal.ofReal (f / (-d))
        else if 0 < d then
          ENNReal.ofReal ((1 - f) / d)
        else
          ⊤ : ENNReal).toReal)⁻¹ =
      if d < 0 then
        (-d) / f
      else if 0 < d then
        d / (1 - f)
      else
        0 := by
  by_cases hneg : d < 0
  · -- The lower-boundary distance is positive, so `toReal` cancels `ofReal`.
    have hendpoint : 0 ≤ f / (-d) :=
      div_nonneg hf.1.le (neg_nonneg.mpr hneg.le)
    have hfne : f ≠ 0 := ne_of_gt hf.1
    have hdne : d ≠ 0 := ne_of_lt hneg
    simp only [ite_eq_left hneg, ENNReal.toReal_ofReal hendpoint]
    field_simp
  · by_cases hpos : 0 < d
    · -- The upper-boundary distance is positive in the positive-slope branch.
      have hendpoint : 0 ≤ (1 - f) / d :=
        div_nonneg (sub_nonneg.mpr hf.2.le) hpos.le
      have hgapne : 1 - f ≠ 0 := ne_of_gt (sub_pos.mpr hf.2)
      have hdne : d ≠ 0 := ne_of_gt hpos
      simp only [ite_eq_right hneg, ite_eq_left hpos, ENNReal.toReal_ofReal hendpoint]
      field_simp
    · -- The infinite parameter in the zero-slope branch has reciprocal coefficient zero.
      simp [hneg, hpos]

end IntersectionCut

namespace ENNReal

/-- The supremum of the extended nonnegative real image of `[0, c]` for `0 ≤ c` is
the image of its right endpoint. -/
theorem sSup_ofReal_image_Icc_zero
    {c : ℝ}
    (hc : 0 ≤ c) :
    sSup (ENNReal.ofReal '' Set.Icc (0 : ℝ) c) = ENNReal.ofReal c := by
  -- The endpoint belongs to the image and bounds every other image point.
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_le_ofReal ht.2
  · exact le_sSup ⟨c, ⟨hc, le_rfl⟩, rfl⟩

/-- The image of the nonnegative real ray under `ENNReal.ofReal` has supremum `⊤`. -/
theorem sSup_ofReal_image_Ici_zero :
    sSup (ENNReal.ofReal '' Set.Ici (0 : ℝ)) = (⊤ : ENNReal) := by
  -- Every finite ENNReal value lies below the image of its real value plus one.
  rw [sSup_eq_top]
  intro c hc
  have hctop : c ≠ ⊤ := lt_top_iff_ne_top.mp hc
  have hreal_nonneg : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hreal_pos : 0 < c.toReal + 1 := by
    linarith
  refine ⟨ENNReal.ofReal (c.toReal + 1), ?_, ?_⟩
  · exact ⟨c.toReal + 1, add_nonneg hreal_nonneg zero_le_one, rfl⟩
  · have hc_eq : c = ENNReal.ofReal c.toReal := by
      symm
      exact ENNReal.ofReal_toReal hctop
    calc
      c = ENNReal.ofReal c.toReal := hc_eq
      _ < ENNReal.ofReal (c.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff hreal_pos).2 (by linarith)

end ENNReal
