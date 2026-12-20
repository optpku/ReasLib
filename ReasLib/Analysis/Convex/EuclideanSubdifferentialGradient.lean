/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Calculus.Gradient.Coordinate
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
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

namespace ReasLib

open Set

/-- The extended-real coordinate lift of a differentiable convex function on Euclidean
space has exactly one supporting slope at each point, represented by its coordinate gradient. -/
theorem coordinateLift_subgradient_eq_singleton_gradient {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (x : Fin n → ℝ) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let fFin := fun y => f (e.symm y)
    subgradientInequalitySet (fun y => (fFin y : EReal)) x =
      {dotProductEquiv ℝ (Fin n) (euclideanGradientAt fFin x)} := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let G : EuclideanSpace ℝ (Fin n) → EReal := fun z => (f z : EReal)
  have hdom : effective_domain G = Set.univ := by
    ext z
    simp [G]
  have hfinite : finite_domain G = Set.univ := by
    ext z
    simp [G]
  have hconv : is_convex_function G := by
    apply (is_convex_function_iff_convexOn_toReal (f := G) (by simp [G])).2
    simpa [G, hdom] using hc
  have hdiff : is_differentiable_at G (e.symm x) := by
    exact ⟨by rw [hfinite, interior_univ]; exact mem_univ _, by simpa [G] using hd (e.symm x)⟩
  let J : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.toContinuousLinearMap
  let g₀ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (e.symm x))
  have himage : J '' subgradientInequalitySet G (e.symm x) = {g₀} := by
    rw [subgradientInequalitySet_eq_subdifferential (by rw [hdom]; exact mem_univ _)]
    rw [← strongDualSubdifferential_eq_image_subdifferential]
    simpa [G, g₀] using
      subdifferential_eq_singleton_gradient_of_differentiableAt G (e.symm x) hconv hdiff
  have hsingle (g : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :
      g ∈ subgradientInequalitySet G (e.symm x) ↔ J g = g₀ := by
    constructor
    · intro hg
      have hm : J g ∈ J '' subgradientInequalitySet G (e.symm x) := ⟨g, hg, rfl⟩
      rwa [himage, mem_singleton_iff] at hm
    · intro hg
      have hm : J g ∈ J '' subgradientInequalitySet G (e.symm x) := by
        rw [himage, mem_singleton_iff, hg]
      obtain ⟨p, hp, heq⟩ := hm
      rwa [J.injective heq] at hp
  let p := dotProductEquiv ℝ (Fin n) (euclideanGradientAt (fun y => f (e.symm y)) x)
  have hp : J (p.comp e.toLinearMap) = g₀ := by
    ext z
    change p (e z) = inner ℝ (gradient f (e.symm x)) z
    change dotProduct (euclideanGradientAt (fun y => f (e.symm y)) x) (e z) = _
    have hdFin : Differentiable ℝ (fun y => f (e.symm y)) := hd.comp e.symm.differentiable
    have heq : (fun z => f (e.symm (e z))) = f := by
      funext z
      rw [e.symm_apply_apply]
    have h := euclideanGradientAt_eq_coords_gradient (x := x) hdFin.differentiableAt
    change e (gradient (fun z => f (e.symm (e z))) (e.symm x)) = _ at h
    rw [heq] at h
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (gradient f (e.symm x)).ofLp z.ofLp =
      dotProduct z.ofLp (star (gradient f (e.symm x)).ofLp)
    simp [dotProduct_comm]
  intro e' fFin
  change subgradientInequalitySet (fun y => (f (e.symm y) : EReal)) x = {p}
  ext g
  have htransport :
      g ∈ subgradientInequalitySet (fun y => (f (e.symm y) : EReal)) x ↔
        g.comp e.toLinearMap ∈ subgradientInequalitySet G (e.symm x) := by
    constructor
    · intro hg
      apply mem_subgradientInequalitySet.mpr
      intro z
      have h := (mem_subgradientInequalitySet.mp hg) (e z)
      simpa [G, map_sub] using h
    · intro hg
      apply mem_subgradientInequalitySet.mpr
      intro y
      have h := (mem_subgradientInequalitySet.mp hg) (e.symm y)
      simpa [G, map_sub] using h
  rw [htransport, hsingle, ← hp, J.injective.eq_iff, mem_singleton_iff]
  constructor
  · intro hg
    apply LinearMap.ext
    intro y
    have heq := LinearMap.congr_fun hg (e.symm y)
    change g (e (e.symm y)) = p (e (e.symm y)) at heq
    rwa [e.apply_symm_apply] at heq
  · rintro rfl
    rfl

end ReasLib
