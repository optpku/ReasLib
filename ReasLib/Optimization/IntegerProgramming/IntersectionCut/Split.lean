/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntersectionCut
public import ReasLib.Optimization.IntegerProgramming.SplitSlab
import ReasLib.Optimization.IntegerProgramming.SplitRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Intersection cuts from split slabs

For a tableau apex strictly inside a split slab, the sign of the split normal
applied to a ray determines its exit point. A negative value gives an intersection
with the lower boundary, a positive value gives one with the upper boundary, and
a parallel ray has infinite exit parameter. The resulting intersection cut uses
reciprocal exit parameters as coefficients, with coefficient zero for parallel rays.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

open scoped BigOperators Matrix

public section

noncomputable section

namespace IntersectionCut

open SplitSlab

variable {n p k : ℕ}

/-- The admissible parameters along a split ray form a closed interval in
the nonparallel cases and the ray `Set.Ici 0` in the parallel case. -/
lemma splitRayAdmissibleParameters_eq_piecewise
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hε : lowerGap hpn π π0 xbar ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin k) :
    IntersectionCut.ray_admissible_parameters (prefixSlab hpn π π0) xbar rays j =
      if _hneg : prefixDot hpn π (rays j) < 0 then
        Set.Icc 0 ((-lowerGap hpn π π0 xbar) / prefixDot hpn π (rays j))
      else if _hpos : 0 < prefixDot hpn π (rays j) then
        Set.Icc 0 ((1 - lowerGap hpn π π0 xbar) / prefixDot hpn π (rays j))
      else
        Set.Ici 0 := by
  let ε := lowerGap hpn π π0 xbar
  let d := prefixDot hpn π (rays j)
  have hnormalize :
      ray_admissible_parameters (prefixSlab hpn π π0) xbar rays j =
        {t : ℝ | 0 ≤ t ∧ 0 ≤ ε + t * d ∧ ε + t * d ≤ 1} := by
    ext t
    rw [mem_ray_admissible_parameters_iff, mem_prefixSlab_iff, prefixDot_add_smul,
      Set.mem_ofPred_eq]
    dsimp [ε, d]
    rw [lowerGap_def]
    constructor
    · rintro ⟨ht, hlo, hhi⟩
      exact ⟨ht, by linarith, by linarith⟩
    · rintro ⟨ht, hlo, hhi⟩
      exact ⟨ht, by linarith, by linarith⟩
  rw [hnormalize]
  simpa only [dite_eq_ite, div_neg_eq_neg_div'] using
    nonnegativeAffineUnitIntervalParameters_eq_piecewise ε d hε

/-- For a lower gap `ε ∈ (0, 1)`, the split ray-intersection parameter `α_j` is
`-ε / (π r̄^j)` when `π r̄^j < 0`, `(1 - ε) / (π r̄^j)` when `π r̄^j > 0`, and `∞` otherwise. -/
theorem splitRayParameter_eq_piecewise
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hε : lowerGap hpn π π0 xbar ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin k) :
    IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j =
      if _hneg : prefixDot hpn π (rays j) < 0 then
        ENNReal.ofReal
          ((-lowerGap hpn π π0 xbar) / prefixDot hpn π (rays j))
      else if _hpos : 0 < prefixDot hpn π (rays j) then
        ENNReal.ofReal
          ((1 - lowerGap hpn π π0 xbar) / prefixDot hpn π (rays j))
      else
        ⊤ := by
  let d : ℝ := prefixDot hpn π (rays j)
  let ε : ℝ := lowerGap hpn π π0 xbar
  rw [ray_intersection_parameter_def,
    splitRayAdmissibleParameters_eq_piecewise hpn π π0 xbar rays hε j]
  by_cases hneg : prefixDot hpn π (rays j) < 0
  · -- In the negative-slope case the admissible parameters are a bounded closed interval.
    have hd : d < 0 := by simpa [d] using hneg
    simp [hneg]
    have hendpoint_nonneg : 0 ≤ (-ε) / d := by
      have hdpos : 0 < -d := by
        linarith
      have : 0 ≤ ε / (-d) := div_nonneg hε.1.le hdpos.le
      have hdne : d ≠ 0 := ne_of_lt hd
      have hrewrite : ε / (-d) = (-ε) / d := by
        field_simp [hdne]
      exact hrewrite ▸ this
    simpa [d, ε] using ENNReal.sSup_ofReal_image_Icc_zero hendpoint_nonneg
  · by_cases hpos : 0 < prefixDot hpn π (rays j)
    · -- In the positive-slope case the bounded interval ends at `(1 - ε) / d`.
      have hd : 0 < d := by simpa [d] using hpos
      simp [hneg, hpos]
      have hendpoint_nonneg : 0 ≤ (1 - ε) / d := by
        have hnum : 0 ≤ 1 - ε := by
          linarith [hε.2]
        exact div_nonneg hnum hd.le
      simpa [d, ε] using ENNReal.sSup_ofReal_image_Icc_zero hendpoint_nonneg
    · -- If the ray is parallel to the split hyperplanes, admissible parameters are unbounded.
      simp [hneg, hpos]
      simpa using ENNReal.sSup_ofReal_image_Ici_zero

/-- For a lower gap in `(0, 1)` and a nonparallel ray, the real split ray-intersection
parameter is the largest nonnegative `α` for which `x̄ + α • r̄^j` stays in the split set. -/
theorem isGreatest_splitRayParameter_of_nonparallel
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hε : lowerGap hpn π π0 xbar ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin k)
    (hj : prefixDot hpn π (rays j) ≠ 0) :
    IsGreatest
      {α : ℝ | 0 ≤ α ∧ xbar + α • rays j ∈ prefixSlab hpn π π0}
      (IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j).toReal := by
  classical
  let d : ℝ := prefixDot hpn π (rays j)
  let ε : ℝ := lowerGap hpn π π0 xbar
  have hset :
      {α : ℝ | 0 ≤ α ∧ xbar + α • rays j ∈ prefixSlab hpn π π0} =
        IntersectionCut.ray_admissible_parameters (prefixSlab hpn π π0) xbar rays j := by
    rfl
  have hparams := splitRayAdmissibleParameters_eq_piecewise hpn π π0 xbar rays hε j
  rcases lt_or_gt_of_ne (by simpa [d] using hj) with hneg | hpos
  · -- Nonparallel with negative slope: the greatest admissible parameter is the right endpoint.
    have hendpoint_nonneg : 0 ≤ (-ε) / d := by
      have hdpos : 0 < -d := by
        linarith
      have : 0 ≤ ε / (-d) := div_nonneg hε.1.le hdpos.le
      have hdne : d ≠ 0 := ne_of_lt hneg
      have hrewrite : ε / (-d) = (-ε) / d := by
        field_simp [hdne]
      exact hrewrite ▸ this
    have hparams' :
        IntersectionCut.ray_admissible_parameters (prefixSlab hpn π π0) xbar rays j =
          Set.Icc 0 ((-ε) / d) := by
      simpa [d, ε, hneg] using hparams
    have hvalue :
        (IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j).toReal =
          (-ε) / d := by
      have hpiece := splitRayParameter_eq_piecewise hpn π π0 xbar rays hε j
      have hparam :
          IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j =
            ENNReal.ofReal ((-ε) / d) := by
        simpa [d, ε, hneg] using hpiece
      calc
        (IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j).toReal
            = (ENNReal.ofReal ((-ε) / d)).toReal := by rw [hparam]
        _ = (-ε) / d := ENNReal.toReal_ofReal hendpoint_nonneg
    rw [hset, hparams', hvalue]
    exact isGreatest_Icc hendpoint_nonneg
  · -- Nonparallel with positive slope: the greatest admissible parameter is the right endpoint.
    have hendpoint_nonneg : 0 ≤ (1 - ε) / d := by
      have hnum : 0 ≤ 1 - ε := by
        linarith [hε.2]
      exact div_nonneg hnum hpos.le
    have hparams' :
        IntersectionCut.ray_admissible_parameters (prefixSlab hpn π π0) xbar rays j =
          Set.Icc 0 ((1 - ε) / d) := by
      have hneg_false : ¬d < 0 := not_lt_of_gt hpos
      simpa [d, ε, hneg_false, hpos] using hparams
    have hvalue :
        (IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j).toReal =
          (1 - ε) / d := by
      have hpiece := splitRayParameter_eq_piecewise hpn π π0 xbar rays hε j
      have hparam :
          IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j =
            ENNReal.ofReal ((1 - ε) / d) := by
        have hneg_false : ¬d < 0 := not_lt_of_gt hpos
        simpa [d, ε, hneg_false, hpos] using hpiece
      calc
        (IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j).toReal
            = (ENNReal.ofReal ((1 - ε) / d)).toReal := by rw [hparam]
        _ = (1 - ε) / d := ENNReal.toReal_ofReal hendpoint_nonneg
    rw [hset, hparams', hvalue]
    exact isGreatest_Icc hendpoint_nonneg

/-- For a lower gap in `(0, 1)`, a ray parallel to the split hyperplanes has
ray-intersection parameter `∞`. -/
theorem splitRayParameter_eq_top_of_parallel
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hε : lowerGap hpn π π0 xbar ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin k)
    (hparallel : prefixDot hpn π (rays j) = 0) :
    IntersectionCut.ray_intersection_parameter (prefixSlab hpn π π0) xbar rays j = ⊤ := by
  -- The piecewise formula collapses to the parallel branch once `π r̄^j = 0`.
  simpa [hparallel] using splitRayParameter_eq_piecewise hpn π π0 xbar rays hε j

/-- The intersection cut for a prefix slab is the inequality `∑ j, x_j / α_j ≥ 1`, where
`α_j` is the real conversion of the split ray-intersection parameter. An infinite
parameter contributes zero. -/
theorem splitIntersectionCut_iff
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ) :
    1 ≤ IntersectionCut.intersection_cut_coeff (prefixSlab hpn π π0) xbar rays ⬝ᵥ x ↔
      1 ≤ ∑ j : Fin k,
        x j /
          (IntersectionCut.ray_intersection_parameter
            (prefixSlab hpn π π0) xbar rays j).toReal := by
  -- Unfold the cut coefficients and rewrite the dot product termwise as division by `αⱼ`.
  simp [IntersectionCut.intersection_cut_coeff, dotProduct, div_eq_mul_inv, mul_comm]

end IntersectionCut
