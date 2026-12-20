/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NegativeLogSum
public import ReasLib.Optimization.LevelSetProjection
public import ReasLib.Optimization.Proximal.LogBarrier

/-!
# Projection onto a positive-product superlevel set

On the positive orthant, a lower bound on the product of the coordinates is
a sublevel condition for the sum of their negative logarithms. The module
evaluates the projection residual at the explicit logarithmic-barrier
proximal coordinates. If a positive multiplier makes their product equal
to the threshold, the vector of those coordinates is the unique projection.
-/

@[expose] public section

open WithLp (toLp)
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- At a positive multiplier `lam`, the level-set residual of the finite negative-log
barrier at level `-log α` is minus the sum of the logarithms of the proximal
coordinates plus `log α`. -/
theorem positiveProductProjectionResidual_eq
    (α : PosReal) (x : EuclideanSpace ℝ ι) (lam : PosReal) :
    level_set_projection_residual PiLp.negativeLogBarrier (-Real.log (α : ℝ)) x (lam : ℝ) =
      -(∑ j, Real.log ((x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2)) +
        Real.log (α : ℝ) := by
  let y : EuclideanSpace ℝ ι :=
    toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2
  have hy_pos : ∀ j, 0 < y j := by
    intro j
    simpa [y] using scalar_log_barrier_candidate_pos (lam : ℝ) (x j) lam.2
  have hprox : prox[((lam : EReal) • PiLp.negativeLogBarrier)] x = {y} := by
    rw [PiLp.negativeLogBarrier,
      PiLp.smul_separableSum (fun _ : ι ↦ negative_log_barrier) (lam : EReal)
        (EReal.coe_nonneg.mpr (le_of_lt lam.2)) (EReal.coe_ne_top _)]
    exact prox_log_barrier_penalty_eq_singleton lam.2 x
  -- Evaluate the residual at the unique proximal point.
  calc
    level_set_projection_residual PiLp.negativeLogBarrier (-Real.log (α : ℝ)) x (lam : ℝ) =
        PiLp.negativeLogBarrier y - (-Real.log (α : ℝ)) := by
          simpa [y] using
            level_set_projection_residual_eq_of_scaled_prox_eq_singleton
              PiLp.negativeLogBarrier (-Real.log (α : ℝ)) x (lam : ℝ) y hprox
    _ = (-(∑ j, Real.log (y j)) + Real.log (α : ℝ) : ℝ) := by
      have hFy : PiLp.negativeLogBarrier y = (((-∑ j, Real.log (y j) : ℝ)) : EReal) := by
        simpa [hy_pos] using PiLp.negativeLogBarrier_apply y
      rw [hFy, ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add]
    _ = -(∑ j, Real.log ((x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2)) +
          Real.log (α : ℝ) := by
      simp [y]

/-- If positive `α` equals the product of the logarithmic-barrier proximal coordinates
at a positive multiplier `lam`, the projection onto the positive-product superlevel
set at `α` is the singleton of the vector with those coordinates. -/
theorem projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_root
    (α : PosReal) (x : EuclideanSpace ℝ ι)
    (lam : PosReal)
    (hroot :
      (α : ℝ) =
        ∏ j, (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2) :
    P[positiveProductSuperlevelSet (α : ℝ)] x =
      {toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2} := by
  rcases separableSum_negative_log_barrier_proper_closed_convex (ι := ι) with
    ⟨hf_proper, hf_closed, hf_convex⟩
  let y : EuclideanSpace ℝ ι :=
    toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2
  have hy_pos : ∀ j, 0 < y j := by
    intro j
    simpa [y] using scalar_log_barrier_candidate_pos (lam : ℝ) (x j) lam.2
  have hlog :
      Real.log (α : ℝ) = ∑ j, Real.log (y j) := by
    -- The root condition becomes a logarithmic identity because every active coordinate is
    -- strictly positive.
    rw [hroot, show (∏ j, (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2) = ∏ j, y j by
      simp [y]]
    rw [Real.log_prod]
    intro j hj
    exact (hy_pos j).ne'
  have hphi : level_set_projection_residual PiLp.negativeLogBarrier (-Real.log (α : ℝ)) x (lam : ℝ) = 0 := by
    -- The product identity gives a zero of the level-set residual.
    have hreal :
        (-(∑ j, Real.log (y j)) + Real.log (α : ℝ) : ℝ) = 0 := by
      linarith
    calc
      level_set_projection_residual PiLp.negativeLogBarrier (-Real.log (α : ℝ)) x (lam : ℝ) =
          (-(∑ j, Real.log (y j)) + Real.log (α : ℝ) : ℝ) := by
            simpa [y] using positiveProductProjectionResidual_eq α x lam
      _ = 0 := by
        exact_mod_cast hreal
  have hsublevel :
      P[PiLp.negativeLogBarrier ⁻¹' Set.Iic (((-Real.log (α : ℝ) : ℝ)) : EReal)] x =
        prox[((lam : EReal) • PiLp.negativeLogBarrier)] x :=
    projection_mapping_sublevel_eq_scaled_prox
      PiLp.negativeLogBarrier (-Real.log (α : ℝ)) hf_proper hf_closed hf_convex x lam hphi
  -- The zero residual identifies the projection with the scaled proximal set.
  calc
    P[positiveProductSuperlevelSet (α : ℝ)] x =
        P[PiLp.negativeLogBarrier ⁻¹' Set.Iic (((-Real.log (α : ℝ) : ℝ)) : EReal)] x := by
          rw [positiveProductSuperlevelSet_eq_sublevelSet α]
    _ = prox[((lam : EReal) • PiLp.negativeLogBarrier)] x := hsublevel
    _ = {y} := by
          rw [PiLp.negativeLogBarrier,
            PiLp.smul_separableSum (fun _ : ι ↦ negative_log_barrier) (lam : EReal)
              (EReal.coe_nonneg.mpr (le_of_lt lam.2)) (EReal.coe_ne_top _)]
          exact prox_log_barrier_penalty_eq_singleton lam.2 x
    _ = {toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2} := by
          simp [y]
