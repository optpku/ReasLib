/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Asymptotics.Defs
import ReasLib.Analysis.Calculus.FDeriv.Taylor
import Mathlib.Tactic.Ring

/-!
# Second-order Taylor formula with gradient and Hessian

Fréchet differentiability near the base point and differentiability of the derivative map
at that point give the gradient–Hessian expansion with a remainder little-o of the squared
increment norm.
-/

open Asymptotics
open scoped Topology

/-- A real-valued function on a real Hilbert space that has a Fréchet derivative near `f`
and whose derivative map is differentiable at `f` admits a second-order Taylor expansion.
The linear and quadratic terms are given by the gradient and Hessian at `f`, and the
remainder is little-o of the squared norm of the increment at zero. -/
public theorem secondOrderTaylorFormulaAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ₁ : ∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f) :
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h := by
  let r : H → ℝ := fun h ↦
    J (f + h) - J f - fderiv ℝ J f h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ J) f h h
  refine ⟨r, hJ₂.second_order_taylor_isLittleO_zero hJ₁, ?_⟩
  intro h
  rw [inner_gradient_left, hessian_inner]
  dsimp [r]
  ring
