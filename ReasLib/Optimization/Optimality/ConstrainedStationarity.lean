module

public import ReasLib.Optimization.Optimality.StationaryPoint
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

universe u

open InnerProductSpace (toDual toDual_apply_apply)
open scoped Gradient RealInnerProductSpace

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Constrained stationarity specializes composite stationarity to a real-valued objective
and the extended indicator of a feasible set. -/
def is_stationary_point_on (f : E → ℝ) (C : Set E) (x : E) : Prop :=
  is_stationary_point (fun y ↦ (f y : EReal)) (extendedIndicator C) x

private theorem neg_gradient_mem_normal_cone_iff (f : E → ℝ) (C : Set E) (x : E) :
    (-toDual ℝ E (∇ f x) : Module.Dual ℝ E) ∈ normal_cone C x ↔
      x ∈ C ∧ ∀ y ∈ C, ⟪∇ f x, y - x⟫ ≥ (0 : ℝ) := by
  constructor
  · intro h
    by_cases hx : x ∈ C
    · refine ⟨hx, fun y hy ↦ ?_⟩
      have hcone := (mem_normal_cone C hx _).1 h
      simpa [toDual_apply_apply, inner_neg_left, neg_nonpos] using hcone y hy
    · exfalso
      simp [normal_cone_eq_empty_of_not_mem C hx] at h
  · rintro ⟨hx, hcone⟩
    refine (mem_normal_cone C hx _).2 fun y hy ↦ ?_
    simpa [toDual_apply_apply, inner_neg_left, neg_nonpos] using hcone y hy

/-- Constrained stationarity is equivalent to differentiability and membership of the negative
gradient functional in the normal cone of the feasible set. -/
@[simp] theorem is_stationary_point_on_iff
    (f : E → ℝ) (C : Set E) (x : E) :
    is_stationary_point_on f C x ↔
      DifferentiableAt ℝ f x ∧
        (-toDual ℝ E (∇ f x) : Module.Dual ℝ E) ∈ normal_cone C x := by
  simp [is_stationary_point_on, is_stationary_point_iff,
    subdifferential_extended_indicator_eq_normal_cone, is_differentiable_at, finite_domain]

/-- A constrained stationary point is equivalent to a feasible differentiable point satisfying
the first-order variational inequality on every feasible displacement. -/
theorem is_stationary_point_on_iff_forall_inner_nonneg (f : E → ℝ) (C : Set E) (x : E) :
    is_stationary_point_on f C x ↔
      DifferentiableAt ℝ f x ∧ x ∈ C ∧ ∀ y ∈ C, ⟪∇ f x, y - x⟫ ≥ (0 : ℝ) := by
  rw [is_stationary_point_on_iff, neg_gradient_mem_normal_cone_iff]

end
end
