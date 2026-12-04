/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.LineSearch
public import Mathlib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.FirstOrder

/-!
# Stationary steps on a search ray

A nonnegative step with zero directional derivative minimizes the profile of
a differentiable convex objective on the search ray. Conversely, any positive
exact step is stationary if the objective is differentiable there. The first
stationary step is defined as the least nonnegative parameter at which the
objective is differentiable and its gradient is orthogonal to the direction.
-/

public section

namespace LineSearch

/-- A feasible step with zero directional gradient attains exact line search on the
nonnegative ray for a differentiable convex objective. -/
theorem IsExact.of_inner_gradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) (h_differentiable : Differentiable ℝ F)
    (h_convex : ConvexOn ℝ Set.univ F) (x d : E) {β : ℝ} (hβ : 0 ≤ β)
    (hstationary : inner ℝ (gradient F (x + β • d)) d = 0) :
    LineSearch.IsExact F x d β := by
  refine (isExact_iff F x d β).mpr ⟨hβ, isMinOn_iff.mpr ?_⟩
  intro t _
  have hsupport := h_convex.firstOrder_of_hasFDerivAt
    (y := x + t • d) (h_differentiable.differentiableAt (x := x + β • d)).hasFDerivAt
    (Set.mem_univ _) (Set.mem_univ _)
  have hsub : (x + t • d) - (x + β • d) = (t - β) • d := by
    rw [sub_smul]
    abel
  rw [hsub, ← inner_gradient_left, inner_smul_right, hstationary, mul_zero, add_zero]
    at hsupport
  exact hsupport

end LineSearch
