/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Gradients and singleton subdifferentials

At an interior point of the finite domain of a convex extended-real function
on a finite-dimensional real inner product space, differentiability is
equivalent to the continuous-dual subdifferential having at most one element.
In that case the subdifferential is the singleton containing the functional
represented by the gradient of the real-valued representative.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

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

/-- Every continuous-dual subgradient of a convex extended-real-valued function at a
differentiability point equals the functional represented by its gradient. -/
lemma eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt
    (f : E → EReal) (x : E) (hconvex : is_convex_function f) (hdiff : is_differentiable_at f x)
    {g : StrongDual ℝ E} (hg : g ∈ ∂ₛf(x)) :
    g = toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) := by
  have hderiv :
      HasFDerivAt (fun y ↦ (f y).toReal)
        (toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)) x :=
    hdiff.2.hasGradientAt.hasFDerivAt
  ext d
  have hg_le :
      (g d : EReal) ≤ directional_derivative f x d := by
    exact subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      hconvex hdiff.1 hg
  have hgrad :
      directional_derivative f x d =
        ((toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) d : ℝ) : EReal) := by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
      directional_derivative_eq_of_mem_interior_of_hasFDerivAt hdiff.1 hderiv d
  have hleft :
      g d ≤ toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) d := by
    -- Compare the subgradient pairing to the directional derivative in direction `d`.
    rw [hgrad] at hg_le
    exact EReal.coe_le_coe_iff.mp hg_le
  have hneg_le :
      (g (-d) : EReal) ≤ directional_derivative f x (-d) := by
    exact subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      hconvex hdiff.1 hg
  have hgrad_neg :
      directional_derivative f x (-d) =
        ((toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) (-d) : ℝ) : EReal) := by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
      directional_derivative_eq_of_mem_interior_of_hasFDerivAt hdiff.1 hderiv (-d)
  have hright :
      toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) d ≤ g d := by
    -- Repeating the argument in direction `-d` yields the reverse inequality.
    rw [hgrad_neg] at hneg_le
    have hneg_real :
        -(g d) ≤ -(toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) d) := by
      simpa using (EReal.coe_le_coe_iff.mp hneg_le)
    linarith
  exact le_antisymm hleft hright

/-- The continuous-dual subdifferential of a differentiable convex extended-real-valued
function is the singleton consisting of the functional represented by its gradient. -/
theorem subdifferential_eq_singleton_gradient_of_differentiableAt
    (f : E → EReal) (x : E) (hconvex : is_convex_function f) (hdiff : is_differentiable_at f x) :
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} := by
  -- Gradient membership and identification of every subgradient give the singleton equality.
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, ?_⟩
  · simpa using toDualGradient_mem_subdifferential_of_convex_differentiableAt hconvex hdiff
  · intro g hg
    exact
      eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt
        f x hconvex hdiff hg

/-- A convex extended-real-valued function with a subsingleton continuous-dual
subdifferential at an interior finite-domain point is differentiable there, and its
subdifferential is the singleton represented by its gradient. -/
theorem StrongDualSubdifferential.differentiableAt_and_eq_singleton
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f))
    (hunique : (∂ₛf(x)).Subsingleton) :
    is_differentiable_at f x ∧ ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} := by
  rcases
      exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton
        f x hconvex hx hunique with
    ⟨g, hg, hdir⟩
  have hderiv :
      HasFDerivAt (fun y ↦ (f y).toReal) g x :=
    hasFDerivAt_toReal_of_directionalDerivativeEq_apply f x hconvex hx hdir
  have hdiff : is_differentiable_at f x := by
    -- The directional-derivative normalization now upgrades to differentiability at `x`.
    exact ⟨hx, hderiv.differentiableAt⟩
  refine ⟨hdiff, ?_⟩
  -- The forward implication identifies the unique subgradient with the gradient dual.
  exact subdifferential_eq_singleton_gradient_of_differentiableAt f x hconvex hdiff

/-- At an interior finite-domain point of a convex extended-real-valued function, the
continuous-dual subdifferential is a subsingleton if and only if the function is differentiable. -/
theorem strongDualSubdifferential_subsingleton_iff_is_differentiable_at
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    (∂ₛf(x)).Subsingleton ↔ is_differentiable_at f x := by
  constructor
  · intro hsubsingleton
    exact
      (StrongDualSubdifferential.differentiableAt_and_eq_singleton
        f x hconvex hx hsubsingleton).1
  · intro hdiff
    rw [subdifferential_eq_singleton_gradient_of_differentiableAt f x hconvex hdiff]
    simp

/-- At an interior finite-domain point of a convex extended-real-valued function, its
continuous-dual subdifferential is the singleton represented by the gradient if and only if
the function is differentiable. -/
theorem subdifferential_eq_singleton_gradient_iff_is_differentiable_at
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} ↔
      is_differentiable_at f x := by
  constructor
  · intro hsub
    have hsubsingleton : (∂ₛf(x)).Subsingleton := by
      rw [hsub]
      simp
    exact
      (strongDualSubdifferential_subsingleton_iff_is_differentiable_at
        f x hconvex hx).1 hsubsingleton
  · intro hdiff
    exact subdifferential_eq_singleton_gradient_of_differentiableAt f x hconvex hdiff
