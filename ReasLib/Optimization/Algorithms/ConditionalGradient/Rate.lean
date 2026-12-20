/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Stepsize
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Step-size estimates for conditional-gradient rates

The diminishing step size `2 / (k + 2)` lies in the unit interval at every iteration.
For a nonnegative gap, the adaptive step size minimizes the quadratic upper model of
the objective change over that interval. When the quadratic coefficient vanishes,
a full step minimizes the resulting linear model.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe u

/-- The predefined diminishing stepsize `2 / (k + 2)` belongs to the unit interval. -/
lemma conditional_gradient_predefined_diminishing_stepsize_mem_Icc
    (k : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize k ∈ Set.Icc (0 : ℝ) 1 := by
  -- Expand the formula and bound `2 / (k + 2)` between `0` and `1`.
  rw [Set.mem_Icc, conditional_gradient_predefined_diminishing_stepsize_eq]
  constructor
  · positivity
  · have hden_pos : 0 < (k + 2 : ℝ) := by
      positivity
    have htwo_le : (2 : ℝ) ≤ (k + 2 : ℝ) := by
      exact_mod_cast (show 2 ≤ k + 2 by omega)
    have hmul : 2 ≤ 1 * (k + 2 : ℝ) := by
      simpa using htwo_le
    exact (div_le_iff₀ hden_pos).2 hmul


variable {E : Type u} [NormedAddCommGroup E]
variable {Lf : NNReal}

/-- The adaptive stepsize minimizes its quadratic upper model over the unit interval. -/
lemma adaptive_stepsize_upper_model_value_le_of_mem_Icc
    {Sx alpha : ℝ} (hSx : 0 ≤ Sx) (halpha : alpha ∈ Set.Icc (0 : ℝ) 1)
    (y q : E) :
    -(conditional_gradient_adaptive_stepsize Sx Lf y q) * Sx +
        ((((conditional_gradient_adaptive_stepsize Sx Lf y q) ^ (2 : ℕ) * (Lf : ℝ)) / 2) *
          ‖q - y‖ ^ (2 : ℕ)) ≤
      -alpha * Sx + (((alpha ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖q - y‖ ^ (2 : ℕ)) := by
  -- Route correction: isolate the source equation (13.28) as a pure scalar minimization lemma,
  -- so the main recurrence proof only has to invoke this comparison after the fundamental
  -- inequality.
  set s := conditional_gradient_adaptive_stepsize Sx Lf y q with hs
  by_cases hdeg : ‖q - y‖ = 0 ∨ Lf = 0
  · -- On the degenerate branch the quadratic term vanishes, so the model is just `-t Sx`.
    have hquad_zero (t : ℝ) :
        (((t ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖q - y‖ ^ (2 : ℕ)) = 0 := by
      rcases hdeg with hnorm | hLf
      · simp [hnorm]
      · simp [hLf]
    rw [hs, conditional_gradient_adaptive_stepsize_eq, ite_eq_left hdeg, hquad_zero 1, hquad_zero alpha]
    nlinarith [hSx, halpha.2]
  · -- On the nondegenerate branch, complete the square around the unclipped minimizer
    -- `r = Sx / (L_f ‖q - y‖²)` and compare squared distances to that center.
    have hnorm_ne : ‖q - y‖ ≠ 0 := by
      intro hnorm
      exact hdeg (Or.inl hnorm)
    have hq_ne : q ≠ y := by
      intro hq
      apply hnorm_ne
      simpa [hq]
    have hLf_ne : Lf ≠ 0 := by
      intro hLf
      exact hdeg (Or.inr hLf)
    rw [hs, conditional_gradient_adaptive_stepsize_of_ne Sx hq_ne hLf_ne]
    let D : ℝ := (Lf : ℝ) * ‖q - y‖ ^ (2 : ℕ)
    let r : ℝ := Sx / D
    have hLf_pos : 0 < (Lf : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr hLf_ne)
    have hnorm_pos : 0 < ‖q - y‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)
    have hD_pos : 0 < D := by
      dsimp [D]
      positivity
    have hrS : Sx = D * r := by
      dsimp [r]
      field_simp [hD_pos.ne']
    have hquad_rewrite (t : ℝ) :
        -t * Sx + (((t ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖q - y‖ ^ (2 : ℕ)) =
          -t * Sx + D * t ^ (2 : ℕ) / 2 := by
      dsimp [D]
      ring
    by_cases hr_le_one : r ≤ 1
    · -- If `r ≤ 1`, the adaptive stepsize is exactly the unclipped minimizer `r`.
      rw [min_eq_right hr_le_one, hquad_rewrite r, hquad_rewrite alpha, hrS]
      have hsq : 0 ≤ (alpha - r) ^ (2 : ℕ) := sq_nonneg (alpha - r)
      nlinarith [hD_pos.le, hsq]
    · -- If `r > 1`, the interval minimizer is the clipped endpoint `1`.
      have hr_one_lt : 1 < r := lt_of_not_ge hr_le_one
      rw [min_eq_left (le_of_lt hr_one_lt), hquad_rewrite 1, hquad_rewrite alpha, hrS]
      have hsq :
          (r - 1) ^ (2 : ℕ) ≤ (r - alpha) ^ (2 : ℕ) := by
        have hr_sub_one_nonneg : 0 ≤ r - 1 := by
          linarith
        have hmono : r - 1 ≤ r - alpha := by
          linarith [halpha.2]
        nlinarith
      nlinarith [hD_pos.le, hsq]


