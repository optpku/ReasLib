/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.UnitBall
public import ReasLib.Optimization.Algorithms.Newton.System
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton dynamics inside and outside the unit interval

For the scalar equation `t / √(1 + t²) = 0`, the derivative is nonzero
everywhere and the Newton map is `t ↦ -t³`. The absolute value after
`k` steps is `|t₀|^(3^k)`.

The orbit tends to zero from `|t₀| < 1`, alternates between the two
endpoints for `|t₀| = 1`, and diverges in absolute value for `|t₀| > 1`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

public section

noncomputable section

namespace NewtonSystem.UnitBall

/-- Every real point is admissible for Newton iteration of `t ↦ t / √(1 + t²)`. -/
private abbrev admissiblePoint (t : ℝ) : NewtonSystem.AdmissiblePoint Real.divSqrtOneAddSq :=
  ⟨t, fderiv_det_ne_zero_of_deriv_ne_zero (Real.deriv_divSqrtOneAddSq_ne_zero t)⟩

/-- The canonical scalar Newton update for `t ↦ t / √(1 + t²)`. -/
@[expose] def step (t : ℝ) : ℝ :=
  NewtonSystem.step Real.divSqrtOneAddSq
    ⟨t, fderiv_det_ne_zero_of_deriv_ne_zero (Real.deriv_divSqrtOneAddSq_ne_zero t)⟩

/-- Newton updates for `t ↦ t / √(1 + t²)` preserve admissibility. -/
private theorem stepPreservesAdmissibility :
    NewtonSystem.StepPreservesAdmissibility Real.divSqrtOneAddSq := by
  intro t
  exact fderiv_det_ne_zero_of_deriv_ne_zero
    (Real.deriv_divSqrtOneAddSq_ne_zero (NewtonSystem.step Real.divSqrtOneAddSq t))

/-- The canonical Newton orbit for `t ↦ t / √(1 + t²)` from the real starting point `t0`. -/
@[expose] def orbit (t0 : ℝ) : ℕ → ℝ :=
  NewtonSystem.orbit Real.divSqrtOneAddSq
    ⟨t0, fderiv_det_ne_zero_of_deriv_ne_zero (Real.deriv_divSqrtOneAddSq_ne_zero t0)⟩
    (by
      intro x
      exact fderiv_det_ne_zero_of_deriv_ne_zero
        (Real.deriv_divSqrtOneAddSq_ne_zero (NewtonSystem.step Real.divSqrtOneAddSq x)))

/-- The canonical scalar Newton orbit at index `k` is the `k`-fold iterate of the scalar step. -/
theorem orbit_eq_iterate (t0 : ℝ) (k : ℕ) :
    orbit t0 k = (step^[k]) t0 := by
  induction k with
  | zero =>
      rfl
  | succ k hk =>
      have hpoint :
          NewtonSystem.orbitPoint Real.divSqrtOneAddSq (admissiblePoint t0)
              stepPreservesAdmissibility k = admissiblePoint (orbit t0 k) :=
        Subtype.ext rfl
      calc
        orbit t0 (k + 1) = step (orbit t0 k) := by
          change NewtonSystem.orbit Real.divSqrtOneAddSq (admissiblePoint t0)
            stepPreservesAdmissibility (k + 1) = step (orbit t0 k)
          rw [NewtonSystem.orbit_succ, hpoint]
          rfl
        _ = (step^[k + 1]) t0 := by rw [hk, Function.iterate_succ_apply']

/-- The Newton update for `t ↦ t / √(1 + t²)` is the negative cubic map `t ↦ -t³`. -/
theorem step_eq_neg_cube (t : ℝ) : step t = -(t ^ (3 : ℕ)) := by
  -- Expand the scalar Newton correction and substitute the reciprocal-cube derivative.
  rw [step, NewtonSystem.step_scalar_def _ t (Real.deriv_divSqrtOneAddSq_ne_zero t),
    Real.deriv_divSqrtOneAddSq, Real.divSqrtOneAddSq]
  let s : ℝ := Real.sqrt (1 + t ^ (2 : ℕ))
  have hs : s ≠ 0 := by
    dsimp [s]
    positivity
  have hsq : s ^ (2 : ℕ) = 1 + t ^ (2 : ℕ) := Real.sq_sqrt (by positivity)
  change t - (t / s) / (1 / s ^ (3 : ℕ)) = -(t ^ (3 : ℕ))
  calc
    _ = t - t * s ^ (2 : ℕ) := by field_simp [hs]
    _ = _ := by
      rw [hsq]
      ring

/-- Each scalar Newton update cubes the magnitude of its input. -/
theorem abs_step_eq_cube (t : ℝ) : |step t| = |t| ^ (3 : ℕ) := by
  rw [step_eq_neg_cube, abs_neg, abs_pow]

/-- The magnitude of the scalar Newton orbit at index `k` is `|t₀|^(3^k)`. -/
theorem abs_orbit_eq_pow (t0 : ℝ) (k : ℕ) :
    |orbit t0 k| = |t0| ^ (3 ^ k) := by
  induction k with
  | zero =>
      -- The zeroth iterate is the starting point, and `3^0 = 1`.
      rw [orbit_eq_iterate]
      simp
  | succ k hk =>
      -- One Newton step raises the current magnitude to the third power.
      rw [orbit_eq_iterate, Function.iterate_succ_apply',
        abs_step_eq_cube]
      rw [show |(step^[k]) t0| = |t0| ^ (3 ^ k) by
        simpa [orbit_eq_iterate] using hk]
      calc
        (|t0| ^ (3 ^ k)) ^ (3 : ℕ) = |t0| ^ (3 ^ k * 3) := by rw [pow_mul]
        _ = |t0| ^ (3 ^ Nat.succ k) := by rw [Nat.pow_succ]

/-- If `|t₀| < 1`, the scalar Newton orbit converges to zero with cubic decay in magnitude. -/
theorem orbit_tendsto_zero_of_abs_lt_one (t0 : ℝ) (ht0 : |t0| < 1) :
    Filter.Tendsto (orbit t0) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ |t0| ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t0) ht0
  simpa only [Function.comp_def, abs_orbit_eq_pow] using
    hpow.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide))

/-- At either real point of magnitude one, two scalar Newton steps return to the starting point. -/
theorem step_isPeriodicPt_of_abs_eq_one (t0 : ℝ) (ht0 : |t0| = 1) :
    Function.IsPeriodicPt step 2 t0 := by
  -- The negative cubic exchanges the two real points of magnitude one.
  have hcases : t0 = 1 ∨ t0 = -1 := by
    rwa [← abs_one, abs_eq_abs] at ht0
  rcases hcases with rfl | rfl <;>
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one] <;>
    norm_num [step_eq_neg_cube]

/-- If the starting point has magnitude one, the scalar Newton orbit repeats after two steps. -/
theorem orbit_add_two_eq_of_abs_eq_one (t0 : ℝ) (ht0 : |t0| = 1) (k : ℕ) :
    orbit t0 (k + 2) = orbit t0 k := by
  have hk := (step_isPeriodicPt_of_abs_eq_one t0 ht0).apply_iterate k
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply] at hk
  simpa only [orbit_eq_iterate, Nat.add_comm] using hk

/-- If the starting point has magnitude greater than one, the magnitude of the scalar Newton orbit
tends to positive infinity. -/
theorem abs_orbit_tendsto_atTop_of_one_lt_abs (t0 : ℝ) (ht0 : 1 < |t0|) :
    Filter.Tendsto (fun k ↦ |orbit t0 k|) Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ |t0| ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ht0
  simpa only [Function.comp_def, abs_orbit_eq_pow] using
    hpow.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide))

end NewtonSystem.UnitBall
