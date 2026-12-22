/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.Algorithms.Subgradient.Projected
public import ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Data.Real.Positive
public import ReasLib.Optimization.LineSearch.Profile

/-!
# Projected gradient iterations and line search

For a nonempty closed convex set, the constrained iteration takes a
gradient step and applies metric projection. Its successor also minimizes
the Euclidean Mirror-C objective with the set's extended indicator.

The formulation with a supplied projector `P` evaluates the line-search
profile using the objective after projection. Under exact projected
line search, the objective at the successor is bounded above by its
value at every positive trial step after projection.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

@[expose] public section
noncomputable section
universe u
open InnerProductSpace (toDualMap)
open scoped Gradient
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- The constrained projected-gradient sequence obtained by specializing the projected-subgradient recursion to the gradient direction and positive stepsizes. -/
def projected_gradient_method (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (t : ℕ → PosReal) (x0 : C) : ℕ → C :=
  projected_subgradient_method C hC_nonempty hC_closed hC_convex
    (fun _ x ↦ ∇ f (x : E)) (fun k ↦ (t k : ℝ)) x0
/-- One projected-gradient step applies metric projection to the current iterate minus its stepsize times the gradient. -/
theorem projected_gradient_method_succ (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (t : ℕ → PosReal) (x0 : C) (k : ℕ) :
    projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E) -
          (t k : ℝ) • ∇ f (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E)) := by
  exact projected_subgradient_method_succ C hC_nonempty hC_closed hC_convex
    (fun _ x ↦ ∇ f (x : E)) (fun j ↦ (t j : ℝ)) x0 k
/-- Coercing a projected-gradient successor to the ambient space yields the metric projection formula. -/
theorem projected_gradient_method_succ_coe (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (t : ℕ → PosReal) (x0 : C) (k : ℕ) :
    (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 (k + 1) : E) =
      projectionPoint C hC_nonempty hC_closed hC_convex
        ((projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E) -
          (t k : ℝ) • ∇ f (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E)) := by
  simpa [projectionPoint] using congrArg (fun y : C ↦ (y : E))
    (projected_gradient_method_succ f C hC_nonempty hC_closed hC_convex t x0 k)
/-- Each projected-gradient iterate minimizes the Euclidean Mirror-C objective with the extended-indicator constraint. -/
theorem projected_gradient_method_step_isMinOn (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (t : ℕ → PosReal) (x0 : C) (k : ℕ) :
    IsMinOn (mirror_c_update_objective (extendedIndicator C)
      (fun y : E ↦ ((((1 / 2 : ℝ) * ‖y‖ ^ (2 : ℕ) : ℝ) : EReal)))
      (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E)
      (toDualMap ℝ E (∇ f (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E))) (t k))
      Set.univ (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 (k + 1) : E) := by
  have hpotential : (fun y : E ↦ ((((1 / 2 : ℝ) * ‖y‖ ^ (2 : ℕ) : ℝ) : EReal))) =
      (fun y : E ↦ (((‖y‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))) := by
    funext y; congr 1; ring
  rw [hpotential]
  apply (ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean.isMinOnMirrorCHalfSquaredNormUpdateIffMemScaledProx (extendedIndicator C)
    (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E)
    (∇ f (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 k : E))
    (projected_gradient_method f C hC_nonempty hC_closed hC_convex t x0 (k + 1) : E) (t k)).2
  rw [prox_scaledExtendedIndicator_eq_singleton_metricProjection C hC_nonempty hC_closed hC_convex]
  simpa [projectionPoint] using projected_gradient_method_succ_coe f C hC_nonempty hC_closed hC_convex t x0 k

namespace GradientProjection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A single projected-gradient update from `f` with step size `τ` is
`P (f + τ • GradientDescent.direction J f)`. -/
def update (P : H → H) (J : H → ℝ) (τ : ℝ) (f : H) : H :=
  P (GradientDescent.update J τ f)

/-- The projected-gradient iterates generated from the projection `P`,
objective `J`, step-size sequence `τ`, and initial guess `f0`. -/
def iterates (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) : ℕ → H
  | 0 => f0
  | v + 1 => update P J (τ v) (iterates P J τ f0 v)

/-- A step-size sequence `τ` is an exact projected line search for
`iterates P J τ f0` when, at each iterate, the line-search profile of the projected
objective `J ∘ P` at the selected step `τ v` is no greater than at any
positive trial step. The selected step itself is unrestricted. -/
def IsExactLineSearch (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) : Prop :=
  ∀ v,
    IsMinOn
      (LineSearch.profile (J ∘ P) (iterates P J τ f0 v)
        (GradientDescent.direction J (iterates P J τ f0 v)))
      (Set.Ioi (0 : ℝ))
      (τ v)

/-- The zeroth projected-gradient iterate is the initial guess `f0`. -/
@[simp] theorem iterates_zero (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) :
    iterates P J τ f0 0 = f0 := rfl

/-- A projected-gradient update is the projected forward-Euler step
`P (f - τ • gradient J f)`. -/
theorem update_eq_projector_sub_smul_gradient
    (P : H → H) (J : H → ℝ) (τ : ℝ) (f : H) :
    update P J τ f = P (f - τ • gradient J f) := by
  rw [update, GradientDescent.update_eq_sub_smul_gradient]

/-- Evaluating the projected line-search profile along the projected-gradient
direction recovers the objective at the algorithm update. -/
theorem profileDirection_apply_eq_update
    (P : H → H) (J : H → ℝ) (f : H) (τ : ℝ) :
    LineSearch.profile (J ∘ P) f (GradientDescent.direction J f) τ =
      J (update P J τ f) := by
  simp only [LineSearch.profile_apply, Function.comp_apply, update, GradientDescent.update_apply]

/-- The projected line-search profile at step `α` is the objective evaluated at
the projection of `x - α • gradient J x`. -/
theorem profile_apply_eq_projector_sub_smul_gradient
    (P : H → H) (J : H → ℝ) (x : H) (α : ℝ) :
    LineSearch.profile (J ∘ P) x (GradientDescent.direction J x) α =
      J (P (x - α • gradient J x)) := by
  rw [profileDirection_apply_eq_update, update_eq_projector_sub_smul_gradient]

/-- The successor iterate is obtained by one projected-gradient update with
step size `τ v`. -/
@[simp] theorem iterates_succ (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) (v : ℕ) :
    iterates P J τ f0 (v + 1) = update P J (τ v) (iterates P J τ f0 v) := rfl

/-- Every successor projected-gradient iterate belongs to any set containing
the range of the projection map `P`. -/
theorem iterates_succ_mem (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H)
    (C : Set H) (hP : ∀ x, P x ∈ C) (v : ℕ) :
    iterates P J τ f0 (v + 1) ∈ C := by
  rw [iterates_succ, update_eq_projector_sub_smul_gradient]
  exact hP _

/-- Characterization of exact projected line search as the pointwise minimizer
condition on the positive projected-search ray. -/
theorem isExactLineSearch_iff (P : H → H) (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) :
    IsExactLineSearch P J τ f0 ↔
      ∀ v,
        IsMinOn
          (LineSearch.profile (J ∘ P) (iterates P J τ f0 v)
            (GradientDescent.direction J (iterates P J τ f0 v)))
          (Set.Ioi (0 : ℝ))
          (τ v) := Iff.rfl

/-- With exact line search, the objective at a successor iterate is at most
the objective at the projected step from the current iterate for any positive
trial step `α`. -/
theorem IsExactLineSearch.le_projectedStep
    {P : H → H} {J : H → ℝ} {τ : ℕ → ℝ} {f0 : H}
    (hLineSearch : IsExactLineSearch P J τ f0) (v : ℕ) {α : ℝ} (hα : 0 < α) :
    J (iterates P J τ f0 (v + 1)) ≤
      J (P (iterates P J τ f0 v - α • gradient J (iterates P J τ f0 v))) := by
  have hmin := (isExactLineSearch_iff P J τ f0).1 hLineSearch v
  rw [isMinOn_iff] at hmin
  simpa only [profile_apply_eq_projector_sub_smul_gradient, iterates_succ,
    update_eq_projector_sub_smul_gradient] using hmin α hα

end GradientProjection

end
