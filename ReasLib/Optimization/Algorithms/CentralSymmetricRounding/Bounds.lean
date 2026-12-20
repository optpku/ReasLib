/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.CentralSymmetricRounding
public import ReasLib.Analysis.Convex.Ellipsoid.Rounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ReasLib.Analysis.Convex.Ellipsoid.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stopping bounds for centrally symmetric rounding

Uniform increases in the log determinant of the ellipsoid matrices telescope
over the steps of a rounding run. An initial centered rounding of radius `R`
and containment of the terminal unit ellipsoid in the body give an upper bound
of `2 * n * log R` on the total increase.

For a terminating run with the required containment and determinant gain at
each continuing step, the first stopping index is at most
`2 * n * γ^2 / (γ - 1)^2 * log R`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

open scoped EllipsoidNotation

namespace CentralSymmetricRoundingMethod

variable {n : ℕ} (method : CentralSymmetricRoundingMethod n)
variable (hTerminate : method.Terminates)

/-- A uniform lower bound on the logarithmic determinant increments gives a linear lower bound
on the total growth up to time `T`. -/
lemma logdet_growth_lower_bound_upto
    {T : ℕ} {c : ℝ}
    (hstep :
      ∀ k : ℕ, k < T →
        c ≤ Real.log (Matrix.det (method.matrix (k + 1))) -
          Real.log (Matrix.det (method.matrix k))) :
    c * (T : ℝ) ≤
      Real.log (Matrix.det (method.matrix T)) - Real.log (Matrix.det (method.matrix 0)) := by
  induction T with
  | zero =>
      -- The empty prefix contributes no logarithmic determinant growth.
      norm_num
  | succ T ih =>
      have hstep_last :
          c ≤ Real.log (Matrix.det (method.matrix (T + 1))) -
            Real.log (Matrix.det (method.matrix T)) :=
        hstep T (Nat.lt_succ_self T)
      have hstep_prefix :
          ∀ k : ℕ, k < T →
            c ≤ Real.log (Matrix.det (method.matrix (k + 1))) -
              Real.log (Matrix.det (method.matrix k)) := by
        intro k hk
        exact hstep k (Nat.lt_trans hk (Nat.lt_succ_self T))
      have hprefix := ih hstep_prefix
      -- Add the final increment to the already-telescoped prefix.
      have hcast : c * ((T + 1 : ℕ) : ℝ) = c * (T : ℝ) + c := by
        norm_num [left_distrib, right_distrib]
      rw [hcast]
      have hshape :
          Real.log (Matrix.det (method.matrix (T + 1))) - Real.log (Matrix.det (method.matrix 0)) =
            (Real.log (Matrix.det (method.matrix (T + 1))) -
              Real.log (Matrix.det (method.matrix T))) +
            (Real.log (Matrix.det (method.matrix T)) - Real.log (Matrix.det (method.matrix 0))) := by
        ring
      rw [hshape]
      linarith

/-- Given an initial centered rounding and unit-ellipsoid containment at every post-update
iterate `k + 1` for `k < method.stoppingIndex hTerminate`, the unit ellipsoid at the first
stopping index lies in the body. -/
lemma unit_ellipsoid_subset_at_stoppingIndex
    {R : ℝ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method.matrix 0) 0)
    (hinner :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        W[1]((method.matrix (k + 1))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n)))) :
    W[1]((method.matrix (method.stoppingIndex hTerminate))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases Nat.eq_zero_or_pos (method.stoppingIndex hTerminate) with hs_zero | hs_pos
  · -- If the stopping index is zero, the initial centered rounding already gives the containment.
    rw [hs_zero]
    simpa using hInitial.unit_matrixEllipsoid_subset
  · -- Otherwise the stopping index is a successor, so the continuing-step hypothesis applies.
    rcases Nat.exists_eq_succ_of_ne_zero hs_pos.ne' with ⟨k, hk⟩
    rw [hk]
    simpa [hk] using hinner k (hk ▸ Nat.lt_succ_self k)

/-- An initial centered rounding of radius `R` and containment of the unit ellipsoid at
iterate `T` in the body bound the total logarithmic determinant growth by `2 n log R`. -/
lemma terminal_logdet_upper_bound_of_rounding_containment
    {R : ℝ} {T : ℕ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method.matrix 0) 0)
    (hFinal : W[1]((method.matrix T)) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.log (Matrix.det (method.matrix T)) - Real.log (Matrix.det (method.matrix 0)) ≤
      2 * (n : ℝ) * Real.log R := by
  exact log_det_sub_le_of_unit_matrixEllipsoid_subset
    (method.matrix_posDef T) (method.matrix_posDef 0) method.one_le_dim
    (hFinal.trans hInitial.subset_beta_ellipsoid)

/-- For `γ > 1`, the coefficient `(γ - 1)^2 / γ^2` is at most the logarithmic gain
`2 log γ - (γ^2 - 1) / γ^2`. -/
lemma gamma_step_gain_lower_bound
    {γ : ℝ} (hγ : 1 < γ) :
    (γ - 1) ^ (2 : ℕ) / γ ^ (2 : ℕ) ≤
      2 * Real.log γ - (γ ^ (2 : ℕ) - 1) / γ ^ (2 : ℕ) := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hlog : 1 - 1 / γ ≤ Real.log γ :=
    by simpa [one_div] using (Real.one_sub_inv_le_log_of_pos hγ_pos)
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hleft :
      (γ - 1) ^ (2 : ℕ) / γ ^ (2 : ℕ) = 1 - 2 / γ + 1 / γ ^ (2 : ℕ) := by
    field_simp [hγ_ne]
    ring
  have hright :
      2 * Real.log γ - (γ ^ (2 : ℕ) - 1) / γ ^ (2 : ℕ) =
        2 * Real.log γ - 1 + 1 / γ ^ (2 : ℕ) := by
    field_simp [hγ_ne]
    ring
  have hlog_two : 2 - 2 / γ ≤ 2 * Real.log γ := by
    have hscaled : 2 * (1 - 1 / γ) ≤ 2 * Real.log γ :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hrewrite : 2 * (1 - 1 / γ) = 2 - 2 / γ := by ring
    rw [hrewrite] at hscaled
    exact hscaled
  rw [hleft, hright]
  nlinarith

/-- For a centrally symmetric rounding run with first stopping index `s`, assume a centered
`R`-rounding initially and unit-ellipsoid containment in the body at every iterate `k + 1`
with `k < s`. If each such step increases the log determinant by at least
`2 log γ - (γ^2 - 1) / γ^2`, then `s ≤ 2 n γ^2 / (γ - 1)^2 * log R`. -/
theorem stoppingIndex_le
    {R : ℝ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method.matrix 0) 0)
    (hinner :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        W[1]((method.matrix (k + 1))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n))))
    (hlogDet :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        Real.log (Matrix.det (method.matrix (k + 1))) ≥
          Real.log (Matrix.det (method.matrix k)) +
            (2 * Real.log method.gamma -
              (method.gamma ^ (2 : ℕ) - 1) / method.gamma ^ (2 : ℕ))) :
    (method.stoppingIndex hTerminate : ℝ) ≤
      2 * (n : ℝ) * method.gamma ^ (2 : ℕ) / (method.gamma - 1) ^ (2 : ℕ) * Real.log R := by
  let c : ℝ := (method.gamma - 1) ^ (2 : ℕ) / method.gamma ^ (2 : ℕ)
  have huniform :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        c ≤ Real.log (Matrix.det (method.matrix (k + 1))) -
          Real.log (Matrix.det (method.matrix k)) := by
    intro k hk
    -- Replace the exact step gain by the simpler uniform coefficient used in the final bound.
    have hgain : c ≤
        2 * Real.log method.gamma -
          (method.gamma ^ (2 : ℕ) - 1) / method.gamma ^ (2 : ℕ) := by
      dsimp [c]
      exact gamma_step_gain_lower_bound method.one_lt_gamma
    have hstep := hlogDet k hk
    linarith
  have hlower := logdet_growth_lower_bound_upto method huniform
  have hfinal :=
    unit_ellipsoid_subset_at_stoppingIndex method hTerminate hInitial hinner
  have hupper :=
    terminal_logdet_upper_bound_of_rounding_containment method hInitial hfinal
  have hc_pos : 0 < c := by
    dsimp [c]
    exact div_pos (pow_pos (sub_pos.mpr method.one_lt_gamma) _) (pow_pos (lt_trans zero_lt_one method.one_lt_gamma) _)
  have hbudget : c * (method.stoppingIndex hTerminate : ℝ) ≤ 2 * (n : ℝ) * Real.log R := by
    linarith
  have hdiv :
      (method.stoppingIndex hTerminate : ℝ) ≤ (2 * (n : ℝ) * Real.log R) / c := by
    exact (le_div_iff₀ hc_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hbudget)
  have hcoeff :
      (2 * (n : ℝ) * Real.log R) / c =
        2 * (n : ℝ) * method.gamma ^ (2 : ℕ) /
          (method.gamma - 1) ^ (2 : ℕ) * Real.log R := by
    dsimp [c]
    have hgamma_ne : method.gamma ≠ 0 := by
      linarith [method.one_lt_gamma]
    have hgamma_sub_ne : method.gamma - 1 ≠ 0 := by
      linarith [method.one_lt_gamma]
    field_simp [hgamma_ne, hgamma_sub_ne]
  rw [hcoeff] at hdiv
  exact hdiv

end CentralSymmetricRoundingMethod
