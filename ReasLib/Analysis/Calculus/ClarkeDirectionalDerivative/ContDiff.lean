/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Clarke directional derivatives of continuously differentiable functions

For a real-valued function that is continuously differentiable at a point,
the moving-base Clarke difference quotient and the fixed-base right-hand
quotient both converge to the Fréchet derivative applied to the given
direction. The real-valued Clarke directional derivative equals that same
directional evaluation.
-/

public section

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a scalar field that is C¹ at a point, the moving Clarke difference quotient
tends to the Fréchet derivative there applied to the prescribed direction. -/
theorem ContDiffAt.clarkeQuotient_tendsto_fderiv
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • d) - f p.1) / p.2)
      (nhdsWithin (x, (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d))
      (nhds (fderiv ℝ f x d)) :=
  (hf.hasStrictFDerivAt one_ne_zero).clarkeQuotient_tendsto d

/-- For a scalar field that is C¹ at a point, the difference quotient based at that
point along a ray tends to its Fréchet derivative in the direction of the ray. -/
theorem ContDiffAt.constantBaseQuotient_tendsto_fderiv
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fderiv ℝ f x d)) := by
  simpa [div_eq_mul_inv, mul_comm] using
    (hf.differentiableAt_one.hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero_right

/-- The real-valued Clarke directional derivative of a scalar field that is C¹ at a
point equals its Fréchet derivative there applied to the prescribed direction. -/
theorem ContDiffAt.clarkeDirectionalDerivReal_eq_fderiv
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    clarkeDirectionalDerivReal f x d = fderiv ℝ f x d := by
  change (clarkeDirectionalDeriv f x d).toReal = fderiv ℝ f x d
  rw [(hf.hasStrictFDerivAt one_ne_zero).clarkeDirectionalDeriv_eq d]
  simp
