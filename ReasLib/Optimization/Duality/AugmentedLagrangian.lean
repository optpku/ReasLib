/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Analysis.Normed.Operator.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Normed.Convex
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Augmented Lagrangians for equality constraints

The augmented Lagrangian adds a multiplier applied to the constraint residual
and a squared-norm penalty to the objective. For a convex objective, an affine
residual, and a nonnegative penalty coefficient, a point minimizes the
augmented Lagrangian exactly when the negative derivative of the multiplier
and penalty terms belongs to the objective's subdifferential at that point.
-/

public section
noncomputable section

/-- The augmented Lagrangian of an objective and an equality-constraint residual.
The multiplier is a continuous linear functional; the primal type carries no extra structure. -/
@[expose]
def augmentedLagrangian {X F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X → ℝ) (r : X → F) (ℓ : F →L[ℝ] ℝ) (ρ : ℝ) (x : X) : ℝ :=
  J x+ℓ (r x)+ρ/2*‖r x‖^2

open Set InnerProductSpace
open scoped Pointwise Topology

/-- A minimum of a convex augmented Lagrangian is a continuous-dual block support.
Only the smooth penalty needs continuity; the convex objective need not be continuous. -/
theorem isMinOn_augmentedLagrangian_iff_subgradient
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : E →L[ℝ] F) (b : F) (ell : F →L[ℝ] ℝ)
    {rho : ℝ} (hrho : 0 ≤ rho) (x : E) :
    IsMinOn (augmentedLagrangian f (fun u => A u - b) ell rho) Set.univ x ↔
      -((ell + rho • toDualMap ℝ F (A x - b)).comp A)
        ∈ subdifferentialAt f x := by
  let q : E → ℝ := fun u => ell (A u - b) + rho / 2 * ‖A u - b‖ ^ 2
  let d : E →L[ℝ] ℝ := (ell + rho • toDualMap ℝ F (A x - b)).comp A
  have hd : HasFDerivAt q d x := by
    have ha := A.hasFDerivAt (x := x) |>.sub_const b
    have h := (ell.hasFDerivAt.comp x ha).add (ha.norm_sq.const_mul (rho / 2))
    convert! h using 1
    ext z
    simp [d, toDualMap_apply_apply]
    ring
  let B : E →ᵃ[ℝ] F := A.toLinearMap.toAffineMap - AffineMap.const ℝ E b
  have hlin : ConvexOn ℝ univ (fun u => ell (A u - b)) := by
    simpa [B, Function.comp_def] using (ell.toLinearMap.convexOn convex_univ).comp_affineMap B
  have hquad : ConvexOn ℝ univ (fun u => rho / 2 * ‖A u - b‖ ^ 2) := by
    simpa [B, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((half_norm_sq_convexOn_univ (E := F)).comp_affineMap B).smul hrho
  have hq : ConvexOn ℝ univ q := hlin.add hquad
  have hsingle : subdifferentialAt q x = {d} := by
    rw [← subdifferentialWithinAt_univ]
    exact subdifferentialWithinAt_eq_singleton (by simp) hq hd
  have hsum : subdifferentialAt (q + f) x = {d} + subdifferentialAt f x := by
    rw [subdifferentialAt_add_eq_of_continuousAt hq hf hd.continuousAt, hsingle]
  have hfun : augmentedLagrangian f (fun u => A u - b) ell rho = q + f := by
    funext u
    change f u + ell (A u - b) + rho / 2 * ‖A u - b‖ ^ 2 =
      (ell (A u - b) + rho / 2 * ‖A u - b‖ ^ 2) + f u
    ring
  rw [hfun, ← zero_mem_subdifferentialWithinAt_iff, subdifferentialWithinAt_univ, hsum]
  change (0 : E →L[ℝ] ℝ) ∈ {d} + subdifferentialAt f x ↔ -d ∈ subdifferentialAt f x
  constructor
  · rintro ⟨a, ha, c, hc, h⟩
    change a + c = 0 at h
    have heq : a = d := ha
    subst a
    have hc' : c = -d := by
      calc
        c = -d + (d + c) := by abel
        _ = -d := by rw [h, add_zero]
    simpa only [hc'] using hc
  · intro h
    exact ⟨d, rfl, -d, h, add_neg_cancel d⟩
