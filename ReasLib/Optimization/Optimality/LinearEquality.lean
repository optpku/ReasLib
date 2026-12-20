/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# First-order optimality under linear equalities

At a differentiable local minimizer on a level set of a linear map, the gradient
is orthogonal to the kernel and therefore lies in the range of the adjoint. In
real Euclidean coordinates this gives a Lagrange multiplier whose image under the
transpose of the constraint matrix is the gradient, even when the matrix has
redundant rows.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 1.4.
-/

public section

open Matrix
open scoped Gradient

namespace IsLocalMinOn

section

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- If `xStar` is feasible and locally minimizes the real-valued function `f` on the linear level
set `{x | L x = b}`, and `f` is differentiable at `xStar`, then its gradient lies in the range
of the adjoint of `L`.

Both signs of every kernel direction are feasible along segments from `xStar`, so the derivative
vanishes on the kernel. In finite-dimensional inner-product spaces, the orthogonal complement of
the kernel is the adjoint range, with no surjectivity assumption on `L`. -/
theorem gradient_mem_adjoint_range
    (f : E → ℝ) (L : E →ₗ[ℝ] F) (b : F)
    {xStar : E} (hf : DifferentiableAt ℝ f xStar) (hxStar : L xStar = b)
    (hmin : IsLocalMinOn f {x | L x = b} xStar) :
    ∇ f xStar ∈ L.adjoint.range := by
  let constraintSet : Set E := {x | L x = b}
  have hxConstraint : xStar ∈ constraintSet := by
    simpa [constraintSet] using hxStar
  have hminConstraint : IsLocalMinOn f constraintSet xStar := by
    simpa [constraintSet] using hmin
  have hconstraint_convex : Convex ℝ constraintSet :=
    (convex_singleton b).linear_preimage L
  have hgrad_orthogonal : ∇ f xStar ∈ L.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro h hh
    have hxPlus : xStar + h ∈ constraintSet := by
      simpa [constraintSet, hh, hxStar]
    have hxMinus : xStar + -h ∈ constraintSet := by
      simpa [constraintSet, hh, hxStar]
    have hpos : h ∈ posTangentConeAt constraintSet xStar := by
      exact mem_posTangentConeAt_of_segment_subset
        (hconstraint_convex.segment_subset hxConstraint hxPlus)
    have hneg : -h ∈ posTangentConeAt constraintSet xStar := by
      exact mem_posTangentConeAt_of_segment_subset
        (hconstraint_convex.segment_subset hxConstraint hxMinus)
    have hderiv : fderiv ℝ f xStar h = 0 :=
      hminConstraint.hasFDerivWithinAt_eq_zero hf.hasFDerivAt.hasFDerivWithinAt hpos hneg
    rw [hf.hasGradientAt.fderiv_apply] at hderiv
    exact hderiv
  rwa [LinearMap.orthogonal_ker] at hgrad_orthogonal

end

/-- If `xStar` is feasible and locally minimizes `f` on the matrix level set
`{x | A.toEuclideanLin x = b}`, and `f` is differentiable at `xStar`, then there is a
Lagrange multiplier in the row-indexed Euclidean space whose image under the transpose of `A`
is the gradient at `xStar`. Over the reals the Euclidean adjoint is represented by the transpose. -/
theorem exists_lagrange_multiplier_transpose {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f xStar) (hxStar : A.toEuclideanLin xStar = b)
    (hmin : IsLocalMinOn f {x | A.toEuclideanLin x = b} xStar) :
    ∃ lamStar : EuclideanSpace ℝ (Fin m), ∇ f xStar = Aᵀ.toEuclideanLin lamStar := by
  rcases
      gradient_mem_adjoint_range
        f A.toEuclideanLin b hf hxStar hmin with
    ⟨lamStar, hlamStar⟩
  have hAdj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  refine ⟨lamStar, ?_⟩
  simpa [hAdj] using hlamStar.symm

end IsLocalMinOn
