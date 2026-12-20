/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/qinz1yang/differential-geometry
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import ReasLib.Analysis.Calculus.FDeriv.Quadratic

/-!
# Second-order Fréchet Taylor expansion

For a function between real normed spaces, differentiability of the first
derivative at one point gives a Peano remainder there. The point and
increment forms share the same estimate.
-/

open Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {f' : E → E →L[ℝ] F} {f'' : E →L[ℝ] E →L[ℝ] F} {x : E}

/-- The second-order Peano formula at an arbitrary base point. -/
public theorem HasFDerivAt.second_order_taylor_isLittleO
    (hD : HasFDerivAt f' f'' x) (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) :
    (fun y => f y - f x - f' x (y - x) - (1 / 2 : ℝ) • f'' (y - x) (y - x))
      =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hsym : f''.flip = f'' := by
    ext v w
    exact (second_derivative_symmetric_of_eventually_of_real hf hD v w).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf
  let P : E → F := fun y => f y - f x - f' x (y - x) - (1 / 2 : ℝ) • f'' (y - x) (y - x)
  let P' : E → E →L[ℝ] F := fun y => f' y - f' x - f'' (y - x)
  have hP (y : E) (hy : y ∈ Metric.ball x r) : HasFDerivAt P (P' y) y := by
    have hs := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
    have hlin : HasFDerivAt (fun z => f' x (z - x)) (f' x) y := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (f' x).hasFDerivAt.comp y hs
    have hquad : HasFDerivAt (fun z => (1 / 2 : ℝ) • f'' (z - x) (z - x))
        (f'' (y - x)) y := (f''.hasFDerivAt_half_self hsym _).comp y hs
    exact (((hball hy).sub_const (f x)).sub hlin).sub hquad
  have hp : P' =o[𝓝[Metric.ball x r] x] (fun y => ‖y - x‖ ^ 1) := by
    simpa only [P', pow_one] using hD.isLittleO.norm_right.mono nhdsWithin_le_nhds
  have h := (convex_ball x r).isLittleO_pow_succ (Metric.mem_ball_self hr)
    (fun y hy => (hP y hy).hasFDerivWithinAt) hp
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at h
  simpa only [P, sub_self, map_zero, smul_zero, sub_zero] using h

/-- The same estimate in terms of displacement from the base point. -/
public theorem HasFDerivAt.second_order_taylor_isLittleO_zero
    (hD : HasFDerivAt f' f'' x) (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) :
    (fun h => f (x + h) - f x - f' x h - (1 / 2 : ℝ) • f'' h h)
      =o[𝓝 (0 : E)] (fun h => ‖h‖ ^ 2) := by
  have ht : Filter.Tendsto (fun h => x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : E => x + h)).tendsto 0
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (hD.second_order_taylor_isLittleO hf).comp_tendsto ht
