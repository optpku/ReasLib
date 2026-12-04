/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.SubdifferentialGradient

/-!
# Euclidean subdifferentials and gradients

A real-valued convex function on a finite-dimensional real inner product space is
differentiable at a point exactly when its Euclidean subdifferential there is a singleton.
The sole subgradient is the gradient. For a differentiable convex function transported to
real coordinates, the coordinate gradient represents its unique supporting linear functional.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

universe u

open InnerProductSpace (toDual toDualMap)
open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A differentiable convex real-valued function has a Euclidean subdifferential consisting
of its gradient. -/
theorem euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    euclideanSubdifferentialAt f x = {∇ f x} := by
  have hconvex : is_convex_function (fun y ↦ (f y : EReal)) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp
    · simpa [effective_domain] using hf
  have hdiff' : is_differentiable_at (fun y ↦ (f y : EReal)) x := by
    simpa [is_differentiable_at, finite_domain, effective_domain] using hdiff
  have hstrong :
      subdifferentialAt f x = {toDual ℝ E (∇ f x)} := by
    simpa [subdifferentialAt] using
      subdifferential_eq_singleton_gradient_of_differentiableAt
        (fun y ↦ (f y : EReal)) x hconvex hdiff'
  ext z
  rw [Set.mem_singleton_iff, mem_euclideanSubdifferentialAt_iff, hstrong, Set.mem_singleton_iff]
  constructor
  · intro hz
    apply (toDualMap ℝ E).injective
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hz
  · intro hz
    simp [hz, InnerProductSpace.toDual_apply_eq_toDualMap_apply]

namespace Euclidean

/-- A singleton Euclidean subdifferential of a convex real-valued function forces
differentiability and identifies its element with the gradient. -/
theorem differentiableAt_and_eq_gradient_of_singleton
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x g : E}
    (hsub : euclideanSubdifferentialAt f x = {g}) :
    DifferentiableAt ℝ f x ∧ g = ∇ f x := by
  have hconvex : is_convex_function (fun y ↦ (f y : EReal)) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp
    · simpa [effective_domain] using hf
  have hsubsingleton : (subdifferentialAt f x).Subsingleton := by
    intro φ hφ ψ hψ
    rcases (toDual ℝ E).surjective φ with ⟨u, rfl⟩
    rcases (toDual ℝ E).surjective ψ with ⟨v, rfl⟩
    have hu : u ∈ euclideanSubdifferentialAt f x := by
      simpa [mem_euclideanSubdifferentialAt_iff, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
        using hφ
    have hv : v ∈ euclideanSubdifferentialAt f x := by
      simpa [mem_euclideanSubdifferentialAt_iff, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
        using hψ
    have hu_eq : u = g := by
      simpa [hsub] using hu
    have hv_eq : v = g := by
      simpa [hsub] using hv
    simp [hu_eq, hv_eq]
  have hx : x ∈ interior (finite_domain (fun y ↦ (f y : EReal))) := by
    simp [finite_domain, effective_domain]
  obtain ⟨hdiff', _⟩ :=
    StrongDualSubdifferential.differentiableAt_and_eq_singleton
      (fun y ↦ (f y : EReal)) x hconvex hx (by simpa [subdifferentialAt] using hsubsingleton)
  have hdiff : DifferentiableAt ℝ f x := by
    simpa [is_differentiable_at, finite_domain, effective_domain] using hdiff'
  have hgrad : euclideanSubdifferentialAt f x = {∇ f x} :=
    euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hf hdiff
  have hg : g ∈ euclideanSubdifferentialAt f x := by
    simp [hsub]
  have hg_eq : g = ∇ f x := by
    simpa [hgrad] using hg
  exact ⟨hdiff, hg_eq⟩

end Euclidean

/-- For a convex real-valued function, differentiability is equivalent to the Euclidean
subdifferential being the singleton containing its gradient. -/
theorem euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} :
    euclideanSubdifferentialAt f x = {∇ f x} ↔ DifferentiableAt ℝ f x := by
  constructor
  · intro hsub
    exact
      (Euclidean.differentiableAt_and_eq_gradient_of_singleton hf hsub).1
  · intro hdiff
    exact euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hf hdiff

end

end
