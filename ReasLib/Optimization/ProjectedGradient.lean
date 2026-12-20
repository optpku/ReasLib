/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Basic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-!
# Projected gradients as right limits

For a nonempty complete convex set, project a negative-gradient trial
point onto the set and divide the displacement from the base point by
the step size. A projected gradient exists when the objective is
differentiable at the base point and this quotient converges as the step
size tends to zero from above. The selected limit satisfies the defining
convergence condition.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 13.
-/

@[expose] public section

noncomputable section

open Filter

namespace ProjectedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The projected-gradient difference quotient is `(P (x - α • ∇ f x) - x) / α`, where
`P` is the nearest-point projection onto the nonempty complete convex set `X`.
Division is implemented by scalar multiplication by `α⁻¹` for every real stepsize. -/
def differenceQuotient
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E) : ℝ → E :=
  fun α ↦
    α⁻¹ •
      (nearestPointProjection X hX_nonempty hX_complete hX_convex (x - α • gradient f x) - x)

/-- At any real stepsize `α`, the projected-gradient difference quotient is the displacement
from `x` to the nearest point in `X` to `x - α • ∇ f x`, scaled by `α⁻¹`. -/
theorem differenceQuotient_apply
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E) (α : ℝ) :
    differenceQuotient X hX_nonempty hX_complete hX_convex f x α =
      α⁻¹ •
        (nearestPointProjection X hX_nonempty hX_complete hX_convex (x - α • gradient f x) - x) :=
  rfl

/-- A vector `g` realizes the projected gradient of `f` at `x` with respect to a nonempty
complete convex feasible set `X` when `f` is differentiable at `x` and the projected-gradient
difference quotient tends to `g` as `α → 0+`. -/
def HasProjectedGradientAt
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x g : E) : Prop :=
  DifferentiableAt ℝ f x ∧
    Tendsto (differenceQuotient X hX_nonempty hX_complete hX_convex f x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds g)

/-- An objective with a projected gradient at `x` is differentiable at `x`. -/
theorem HasProjectedGradientAt.differentiableAt
    {X : Set E} {hX_nonempty : X.Nonempty} {hX_complete : IsComplete X}
    {hX_convex : Convex ℝ X} {f : E → ℝ} {x g : E}
    (hg : HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) :
    DifferentiableAt ℝ f x :=
  hg.1

/-- If `g` realizes the projected gradient at `x`, the difference quotient tends to `g`
along positive stepsizes approaching zero. -/
theorem HasProjectedGradientAt.tendsto
    {X : Set E} {hX_nonempty : X.Nonempty} {hX_complete : IsComplete X}
    {hX_convex : Convex ℝ X} {f : E → ℝ} {x g : E}
    (hg : HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) :
    Tendsto (differenceQuotient X hX_nonempty hX_complete hX_convex f x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds g) :=
  hg.2

/-- The projected gradient of `f` at `x` for a nonempty complete convex feasible set `X`
is the right limit of `(P (x - α • ∇ f x) - x) / α` as `α → 0+`, where `P` is the
nearest-point projection onto `X`. The hypothesis `hlim` says that `f` is differentiable
at `x` and some vector realizes this limit. -/
def limit
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E)
    (hlim : ∃ g, HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) : E :=
  by
    let _ := hlim
    exact Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (differenceQuotient X hX_nonempty hX_complete hX_convex f x)

/-- A vector `g` is the projected gradient at `x` exactly when `f` is differentiable there
and the rescaled nearest-point displacement converges to `g` as the stepsize tends to zero
from above. -/
theorem hasProjectedGradientAt_iff
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x g : E) :
    HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g ↔
      DifferentiableAt ℝ f x ∧
        Tendsto
          (fun α : ℝ ↦ α⁻¹ •
            (nearestPointProjection X hX_nonempty hX_complete hX_convex (x - α • gradient f x) -
              x))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds g) :=
  Iff.rfl

/-- If a projected gradient exists, the selected right limit satisfies the projected-gradient
condition of differentiability and convergence of the difference quotient. -/
theorem hasProjectedGradientAt_limit
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E)
    (hlim : ∃ g, HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) :
    HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x
      (limit X hX_nonempty hX_complete hX_convex f x hlim) := by
  refine ⟨?_, ?_⟩
  · rcases hlim with ⟨g, hg⟩
    exact hg.differentiableAt
  · exact tendsto_nhds_limUnder <| by
      rcases hlim with ⟨g, hg⟩
      exact ⟨g, hg.tendsto⟩

/-- Existence of a projected gradient implies that the objective is differentiable at the
base point. -/
theorem differentiableAt_of_exists
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E)
    (hlim : ∃ g, HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) :
    DifferentiableAt ℝ f x :=
  (hasProjectedGradientAt_limit X hX_nonempty hX_complete hX_convex f x hlim).1

/-- When a projected gradient exists, the difference quotient converges to the selected
projected-gradient vector as the positive stepsize tends to zero. -/
theorem tendsto_limit
    (X : Set E) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (f : E → ℝ) (x : E)
    (hlim : ∃ g, HasProjectedGradientAt X hX_nonempty hX_complete hX_convex f x g) :
    Tendsto (differenceQuotient X hX_nonempty hX_complete hX_convex f x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (limit X hX_nonempty hX_complete hX_convex f x hlim)) :=
  (hasProjectedGradientAt_limit X hX_nonempty hX_complete hX_convex f x hlim).2

end ProjectedGradient
