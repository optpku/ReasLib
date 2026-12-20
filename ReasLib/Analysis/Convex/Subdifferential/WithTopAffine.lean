/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine pullback of subgradients for functions with positive infinity

For a function valued in `WithTop ℝ`, an affine precomposition pulls a
subgradient at the image point back by the adjoint of the linear part.
The resulting adjoint image is contained in the subdifferential of the
composition. For a real matrix in Euclidean coordinates, the adjoint acts
by the transpose.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

public section

open scoped WithTopConvexAnalysis

universe u v

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On finite-dimensional real inner product spaces, precomposing by an affine map pulls a
subgradient back along the adjoint of the linear part. -/
theorem IsSubgradientAt.comp_affineMap
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : W → WithTop ℝ} {g : V →ᵃ[ℝ] W} {x0 : V} {h : W}
    (hh : IsSubgradientAt f (g x0) h) :
    IsSubgradientAt (f ∘ g) x0 (g.linear.adjoint h) := by
  refine ⟨?_, ?_⟩
  · simpa [Function.comp] using hh.mem_dom
  · intro y hy
    have hy' : g y ∈ dom f := by
      simpa [Function.comp] using hy
    have hineq := hh.2 hy'
    have hgsub : g y - g x0 = g.linear (y - x0) := by
      simpa using (AffineMap.linear_apply_vsub g y x0).symm
    have hinner : inner ℝ h (g y - g x0) = inner ℝ (g.linear.adjoint h) (y - x0) := by
      rw [hgsub]
      exact (LinearMap.adjoint_inner_left g.linear (y - x0) h).symm
    rw [hinner] at hineq
    simpa [Function.comp] using hineq

/-- For an affine map `g` between finite-dimensional real inner product spaces and a
`WithTop ℝ`-valued function `f`, the adjoint of the linear part of `g` maps the subdifferential
of `f` at `g x` into the subdifferential of `f ∘ g` at `x`. In Euclidean coordinates
`g y = A y + b`, this adjoint is the transpose `Aᵀ`. -/
theorem WithTopConvexAnalysis.subdifferential_comp_affineMap_subset
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → WithTop ℝ} {g : E →ᵃ[ℝ] F} {x : E} :
    g.linear.adjoint '' (∂ f((g x))) ⊆ ∂ (f ∘ g)(x) := by
  rintro _ ⟨h, hh, rfl⟩
  exact mem_subdifferential_iff.mpr ((mem_subdifferential_iff.mp hh).comp_affineMap)
