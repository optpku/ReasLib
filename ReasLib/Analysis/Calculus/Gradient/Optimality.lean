/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# First-order conditions for a minimum

The totalized gradient vanishes at an unconstrained local or global
minimum. When the function is differentiable at the minimizer, the module
also gives a zero-gradient witness. For a differentiable minimizer on an
affine subspace, the gradient is orthogonal to its direction space because
both signs of each direction are feasible.
-/

open Filter
open scoped Gradient Topology

noncomputable section

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A local minimizer of a real-valued function on a complete real inner-product space has
vanishing totalized gradient. -/
theorem IsLocalMin.gradient_eq_zero
    {f : E → ℝ} {xStar : E} (hmin : IsLocalMin f xStar) :
    ∇ f xStar = 0 := by
  by_cases hf : DifferentiableAt ℝ f xStar
  · have hstationary : HasGradientAt f 0 xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [IsLocalMin.fderiv_eq_zero hmin] using hf.hasFDerivAt
    exact hstationary.gradient
  · simpa using gradient_eq_zero_of_not_differentiableAt hf

/-- A differentiable local minimizer carries the canonical zero-gradient witness. -/
theorem IsLocalMin.hasGradientAt_zero_of_differentiableAt
    {f : E → ℝ} {xStar : E} (hmin : IsLocalMin f xStar) (hf : DifferentiableAt ℝ f xStar) :
    HasGradientAt f 0 xStar := by
  convert hf.hasGradientAt using 1
  exact (hmin.gradient_eq_zero).symm

/-- A global minimizer on `Set.univ` has vanishing totalized gradient. -/
theorem IsMinOn.gradient_eq_zero
    {f : E → ℝ} {xStar : E} (hmin : IsMinOn f Set.univ xStar) :
    ∇ f xStar = 0 := by
  exact (hmin.isLocalMin (by simp)).gradient_eq_zero

/-- A differentiable global minimizer on `Set.univ` carries the canonical zero-gradient witness. -/
theorem IsMinOn.hasGradientAt_zero_of_differentiableAt
    {f : E → ℝ} {xStar : E} (hf : DifferentiableAt ℝ f xStar)
    (hmin : IsMinOn f Set.univ xStar) :
    HasGradientAt f 0 xStar := by
  convert hf.hasGradientAt using 1
  exact (hmin.gradient_eq_zero).symm

/-- If `f` is differentiable at a feasible point `x` that minimizes `f` on an affine
subspace `s`, then the gradient at `x` is orthogonal to every vector in `s.direction`.
Translations in both signs of a direction vector stay in the subspace, so both vectors lie in
the positive tangent cone at `x`. -/
theorem IsMinOn.inner_gradient_eq_zero_of_mem_affine_direction
    {f : E → ℝ} {x : E} {s : AffineSubspace ℝ E}
    (hf : DifferentiableAt ℝ f x) (hx : x ∈ s) (hmin : IsMinOn f (s : Set E) x)
    {v : E} (hv : v ∈ s.direction) :
    inner ℝ (∇ f x) v = 0 := by
  have hv_eventually :
      ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ (s : Set E) := by
    filter_upwards with t
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (s.direction.smul_mem t hv) hx
  have hv_pos :
      v ∈ posTangentConeAt (s : Set E) x := by
    exact mem_posTangentConeAt_of_frequently_mem hv_eventually.frequently
  have hnegv_eventually :
      ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (-v) ∈ (s : Set E) := by
    filter_upwards with t
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction
        (s.direction.smul_mem t (Submodule.neg_mem _ hv)) hx
  have hnegv_pos :
      -v ∈ posTangentConeAt (s : Set E) x := by
    exact mem_posTangentConeAt_of_frequently_mem hnegv_eventually.frequently
  have hderiv :
      (fderiv ℝ f x : E →L[ℝ] ℝ) v = 0 := by
    exact
      hmin.isLocalMinOn.hasFDerivWithinAt_eq_zero
        hf.hasFDerivAt.hasFDerivWithinAt hv_pos hnegv_pos
  simpa only [hf.hasGradientAt.fderiv_apply] using hderiv

end
