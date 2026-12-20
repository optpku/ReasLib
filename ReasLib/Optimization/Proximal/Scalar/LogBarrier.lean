/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Convex.NegativeLog
public import ReasLib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Proximal mapping of the scalar logarithmic barrier

For a positive weight `λ`, the proximal mapping of the negative logarithm on
the positive ray is the singleton containing `(x + √(x² + 4λ)) / 2`. At this
positive root `r`, the objective gap at a positive point `u` is the sum of
`λ (u/r - 1 - log (u/r))` and half the squared distance to `r`. The logarithm
inequality gives minimality and the squared distance gives uniqueness. The
objective is infinite at nonpositive points.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

/-- At a positive root of `r² - x r - λ = 0`, the logarithmic proximal objective difference at positive u equals `λ (u/r - 1 - log (u/r)) + (u-r)²/2`. -/
theorem scalar_log_barrier_objective_gap
    (lam x r u : ℝ) (hroot : r ^ 2 - x * r - lam = 0) (hu : 0 < u) (hr : 0 < r) :
    -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) =
      lam * ((u / r) - 1 - Real.log (u / r)) + (1 / 2 : ℝ) * (u - r) ^ 2 := by
  -- Rewrite the logarithm through `log (u / r)` and then use the root identity to cancel the
  -- linear terms.
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hlog : Real.log (u / r) = Real.log u - Real.log r := by
    rw [Real.log_div hu.ne' hr_ne]
  have hlam : lam = r ^ 2 - x * r := by
    linarith
  rw [hlog, hlam]
  field_simp [hr_ne]
  ring

/-- For positive λ, the proximal mapping of the scaled negative-log barrier is the singleton `{(x + √(x² + 4 λ)) / 2}`. -/
theorem prox_scalar_log_barrier_penalty_eq_singleton
    (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    prox[(lam : EReal) • negative_log_barrier] x =
      {(x + Real.sqrt (x ^ 2 + 4 * lam)) / 2} := by
  let r : ℝ := (x + Real.sqrt (x ^ 2 + 4 * lam)) / 2
  have hr_pos : 0 < r := by
    simpa [r] using scalar_log_barrier_candidate_pos lam x hlam
  have hr_value :
      proximal_objective ((lam : EReal) • negative_log_barrier) x r =
        (((-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2 : ℝ)) : EReal) := by
    -- The candidate lies in the positive domain of the barrier.
    simp [proximal_objective_apply, negative_log_barrier, hr_pos, Pi.smul_apply, smul_eq_mul]
  have hr_root : r ^ 2 - x * r - lam = 0 := by
    simpa [r] using scalar_log_barrier_candidate_root_eq lam x hlam
  have hr_mem : r ∈ prox[(lam : EReal) • negative_log_barrier] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro u
    by_cases hu : 0 < u
    · have hu_value :
          proximal_objective ((lam : EReal) • negative_log_barrier) x u =
            (((-lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
        simp [proximal_objective_apply, negative_log_barrier, hu, Pi.smul_apply, smul_eq_mul]
      -- Use the canonical `t - 1 - log t` nonnegativity after normalizing by the root `r`.
      have hgap :
          -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 -
              (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) =
            lam * ((u / r) - 1 - Real.log (u / r)) + (1 / 2 : ℝ) * (u - r) ^ 2 := by
        exact scalar_log_barrier_objective_gap lam x r u hr_root hu hr_pos
      have hlog_nonneg : 0 ≤ (u / r) - 1 - Real.log (u / r) := by
        have hratio : 0 < u / r := div_pos hu hr_pos
        have hineq := Real.log_le_sub_one_of_pos hratio
        nlinarith
      have hsub :
          0 ≤ -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 -
              (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) := by
        rw [hgap]
        positivity
      have hmain :
          -lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2 ≤
            -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 := by
        linarith
      rw [hr_value, hu_value]
      exact_mod_cast hmain
    · have hlamE : (0 : EReal) < (lam : EReal) := by
        exact_mod_cast hlam
      have htop : proximal_objective ((lam : EReal) • negative_log_barrier) x u = ⊤ := by
        -- At nonpositive points the barrier is `⊤`, and positive scaling preserves `⊤`.
        calc
          proximal_objective ((lam : EReal) • negative_log_barrier) x u
              = ((lam : EReal) * ⊤) +
                  ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                    simp [proximal_objective_apply, negative_log_barrier, hu, Pi.smul_apply,
                      smul_eq_mul]
          _ = ⊤ + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                rw [EReal.mul_top_of_pos hlamE]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop]
      simp
  refine Set.eq_singleton_iff_unique_mem.2 ?_
  constructor
  · exact hr_mem
  · intro y hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hr_mem
    have hy_le :
        proximal_objective ((lam : EReal) • negative_log_barrier) x y ≤
          proximal_objective ((lam : EReal) • negative_log_barrier) x r := hy r
    have hr_le :
        proximal_objective ((lam : EReal) • negative_log_barrier) x r ≤
          proximal_objective ((lam : EReal) • negative_log_barrier) x y := hr_mem y
    have hr_finite : proximal_objective ((lam : EReal) • negative_log_barrier) x r < ⊤ := by
      rw [hr_value]
      exact EReal.coe_lt_top _
    have hy_pos : 0 < y := by
      by_contra hy_nonpos
      have hlamE : (0 : EReal) < (lam : EReal) := by
        exact_mod_cast hlam
      have htop : proximal_objective ((lam : EReal) • negative_log_barrier) x y = ⊤ := by
        calc
          proximal_objective ((lam : EReal) • negative_log_barrier) x y
              = ((lam : EReal) * ⊤) +
                  ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                    simp [proximal_objective_apply, negative_log_barrier, hy_nonpos, Pi.smul_apply,
                      smul_eq_mul]
          _ = ⊤ + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                rw [EReal.mul_top_of_pos hlamE]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hy_le
      exact (not_le_of_gt hr_finite) hy_le
    have hy_value :
        proximal_objective ((lam : EReal) • negative_log_barrier) x y =
          (((-lam * Real.log y + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
      simp [proximal_objective_apply, negative_log_barrier, hy_pos, Pi.smul_apply, smul_eq_mul]
    have hcy :
        -lam * Real.log y + (1 / 2 : ℝ) * (y - x) ^ 2 =
          -lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2 := by
      rw [hy_value, hr_value] at hy_le hr_le
      exact_mod_cast le_antisymm hy_le hr_le
    -- Equality in the normalized objective gap forces the square term to vanish.
    have hgap :
        -lam * Real.log y + (1 / 2 : ℝ) * (y - x) ^ 2 -
            (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) =
          lam * ((y / r) - 1 - Real.log (y / r)) + (1 / 2 : ℝ) * (y - r) ^ 2 := by
      exact scalar_log_barrier_objective_gap lam x r y hr_root hy_pos hr_pos
    have hsum_zero :
        lam * ((y / r) - 1 - Real.log (y / r)) + (1 / 2 : ℝ) * (y - r) ^ 2 = 0 := by
      rw [← hgap, hcy]
      ring
    have hlog_nonneg : 0 ≤ (y / r) - 1 - Real.log (y / r) := by
      have hratio : 0 < y / r := div_pos hy_pos hr_pos
      have hineq := Real.log_le_sub_one_of_pos hratio
      nlinarith
    have hterm_nonneg : 0 ≤ lam * ((y / r) - 1 - Real.log (y / r)) := by
      nlinarith [hlam, hlog_nonneg]
    have hsqhalf : (1 / 2 : ℝ) * (y - r) ^ 2 = 0 := by
      nlinarith [hsum_zero, hterm_nonneg]
    have hsquare : (y - r) ^ 2 = 0 := by
      nlinarith [hsqhalf]
    have hyr : y - r = 0 := sq_eq_zero_iff.mp hsquare
    have hy_eq_r : y = r := sub_eq_zero.mp hyr
    simpa [r] using hy_eq_r
