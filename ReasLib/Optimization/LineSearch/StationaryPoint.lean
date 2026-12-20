/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch
public import Mathlib.Analysis.Convex.Function
public import ReasLib.Optimization.LineSearch.Step
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Optimization.LineSearch.ProfileDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.OrderClosed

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

section FirstStationary

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A first stationary line-search step along `d` from `x` is the least nonnegative
parameter `α` at which `f` is differentiable at `x + α • d` and the gradient there
has zero inner product with `d`. -/
@[expose]
def IsFirstStationary (f : E → ℝ) (x d : E) (αk : ℝ) : Prop :=
  IsLeast
    {α : ℝ |
      0 ≤ α ∧
        DifferentiableAt ℝ f (x + α • d) ∧
          inner ℝ (gradient f (x + α • d)) d = 0}
    αk

/-- The first stationary step is characterized by leastness among the nonnegative
parameters at which the objective is differentiable and its directional gradient vanishes. -/
theorem isFirstStationary_iff
    (f : E → ℝ) (x d : E) (αk : ℝ) :
    IsFirstStationary f x d αk ↔
      IsLeast
        {α : ℝ |
          0 ≤ α ∧
            DifferentiableAt ℝ f (x + α • d) ∧
              inner ℝ (gradient f (x + α • d)) d = 0}
        αk :=
  Iff.rfl

/-- A first stationary line-search step is nonnegative. -/
theorem IsFirstStationary.nonneg
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationary f x d αk) :
    0 ≤ αk :=
  h.1.1

/-- The objective is differentiable at the point selected by a first stationary step. -/
theorem IsFirstStationary.differentiableAt_step
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationary f x d αk) :
    DifferentiableAt ℝ f (x + αk • d) :=
  h.1.2.1

/-- At a first stationary step, the gradient is orthogonal to the search direction. -/
theorem IsFirstStationary.stationary
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationary f x d αk) :
    inner ℝ (gradient f (x + αk • d)) d = 0 :=
  h.1.2.2

/-- A first stationary step is at most every nonnegative parameter at which the objective
is differentiable and its directional gradient vanishes. -/
theorem IsFirstStationary.minimal
    {f : E → ℝ} {x d : E} {αk α : ℝ}
    (h : IsFirstStationary f x d αk)
    (hα : 0 ≤ α)
    (hDiff : DifferentiableAt ℝ f (x + α • d))
    (hStat : inner ℝ (gradient f (x + α • d)) d = 0) :
    αk ≤ α :=
  h.2 ⟨hα, hDiff, hStat⟩

end FirstStationary

end LineSearch

section PositiveExactStep

open scoped Gradient

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/-- At a positive exact line-search step on the nonnegative ray, the gradient of an everywhere
differentiable objective is orthogonal to the search direction. -/
lemma exactLineSearch_stationary_inner_eq_zero_of_pos
    (f : Point → ℝ) (xk dk : Point) (αk : ℝ)
    (hαk : 0 < αk)
    (h_exactLineSearch : IsExactLineSearchStepOnNonnegativeRay f xk dk αk)
    (h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x) :
    inner ℝ (∇ f (xk + αk • dk)) dk = 0 := by
  -- Positive exact steps lie in the interior of `Set.Ici 0`, so exact optimality gives a
  -- genuine local minimum for the ray profile.
  have hnhds : Set.Ici 0 ∈ nhds αk := Ici_mem_nhds hαk
  have hlocal : IsLocalMin (LineSearch.profile f xk dk) αk :=
    h_exactLineSearch.isMinOn.isLocalMin hnhds
  have hderivzero : deriv (LineSearch.profile f xk dk) αk = 0 := hlocal.deriv_eq_zero
  -- The derivative of the line-search objective is the gradient paired with the search direction.
  have hderiv :
      deriv (LineSearch.profile f xk dk) αk =
        inner ℝ (∇ f (xk + αk • dk)) dk :=
    (h_hasGradient (xk + αk • dk)).deriv_lineSearchObjective_apply (x := xk) (d := dk) (t := αk)
  exact hderiv.symm.trans hderivzero

end PositiveExactStep
