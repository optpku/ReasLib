/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Convex.Subdifferential.Basic
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

universe u


open InnerProductSpace (toDual)
open scoped Gradient Topology

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → EReal} {xStar : E}

/-- The gradient functional of a convex extended-real-valued function belongs to its algebraic
subdifferential at every point where the function is differentiable. -/
lemma toDualGradient_mem_subdifferential_of_convex_differentiableAt
    (hfconvex : is_convex_function f)
    (hdiff : is_differentiable_at f xStar) :
    (toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E) ∈
      subdifferential f xStar := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨(interior_subset hdiff.1).1, ?_⟩
  intro y hy
  have hline :
      HasLineDerivAt ℝ (fun z ↦ (f z).toReal)
        (toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar))
        xStar (y - xStar) := by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
      hdiff.2.hasGradientAt.hasFDerivAt.hasLineDerivAt (y - xStar)
  have hright :
      HasDerivWithinAt (fun t : ℝ ↦ (f (xStar + t • (y - xStar))).toReal)
        (toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar)) (Set.Ioi 0) 0 :=
    hline.hasDerivWithinAt
  have hdir := hasDirectionalDerivativeAtOfHasDerivWithinAtIoi
    f xStar (y - xStar) hdiff.1 hright
  have hbound := value_ge_value_add_directional_derivative_at_interior_finite_domain
    f xStar y hfconvex hdiff.1 hy
  rw [directional_derivative_eq_of_has_directional_derivative_at hdir] at hbound
  exact hbound
