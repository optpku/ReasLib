/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.Analysis.Seminorm.ExtendedDual

/-!
# Gram seminorms of finite families

The Gram seminorm of a coefficient vector is the norm of the corresponding linear
combination. It is also the square root of the quadratic form of the Gram matrix,
and it is a norm when the coefficient map is injective. Its extended-real dual
is the support function of the Gram unit ball and agrees with the ordinary dual
norm in the norm case.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- The linear combination map on Euclidean coefficient space determined by a finite family
of vectors in a real inner-product space. -/
def familyCombination (A : ι → M) : EuclideanSpace ℝ ι →ₗ[ℝ] M :=
  (Fintype.linearCombination ℝ A).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The coefficient map evaluates to the finite sum of the family weighted by the coordinates. -/
theorem familyCombination_apply (A : ι → M) (h : EuclideanSpace ℝ ι) :
    familyCombination A h = ∑ i, h i • A i :=
  rfl

/-- The Gram seminorm of a finite family is the pullback of the ambient norm along its
Euclidean coefficient map. -/
abbrev gramSeminorm (A : ι → M) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.comp (normSeminorm ℝ M) (familyCombination A)

/-- The Gram seminorm is the norm of the corresponding coefficient combination. -/
theorem gramSeminorm_apply (A : ι → M) (h : EuclideanSpace ℝ ι) :
    gramSeminorm A h = ‖∑ i, h i • A i‖ :=
  rfl

/-- The extended-real dual of the Gram seminorm is the support function of its unit ball,
including when the family has a nontrivial kernel in coefficient space. -/
def gramDualSeminorm (A : ι → M) : EuclideanSpace ℝ ι → EReal :=
  (gramSeminorm A).extendedDual

/-- The Gram dual at `g` is the support value of the closed Gram unit ball in direction `g`. -/
theorem gramDualSeminorm_apply (A : ι → M) (g : EuclideanSpace ℝ ι) :
    gramDualSeminorm A g =
      SupportFunction.support_function_primal {h : EuclideanSpace ℝ ι | gramSeminorm A h ≤ 1} g :=
  rfl

/-- The Gram seminorm is the square root of the quadratic form of the Gram matrix. -/
theorem gramSeminorm_eq_sqrt_gram (A : ι → M) (h : EuclideanSpace ℝ ι) :
    gramSeminorm A h = Real.sqrt (dotProduct h ((Matrix.gram ℝ A).mulVec h)) := by
  have hgram :
      dotProduct h ((Matrix.gram ℝ A).mulVec h) =
        inner ℝ (∑ i, h i • A i) (∑ i, h i • A i) := by
    simpa using (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) A h h)
  rw [gramSeminorm_apply, hgram, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

/-- An injective coefficient map makes the Gram seminorm a genuine norm. -/
theorem gramSeminorm_isNorm (A : ι → M) (hA : Function.Injective (familyCombination A)) :
    (gramSeminorm A).IsNorm :=
  Seminorm.instIsNormNormSeminorm.comp_of_injective (familyCombination A) hA

/-- For a separated Gram seminorm, the extended dual is the real dual norm coerced to
`EReal`. -/
theorem gramDualSeminorm_eq_dualNorm (A : ι → M) [(gramSeminorm A).IsNorm]
    (g : EuclideanSpace ℝ ι) :
    gramDualSeminorm A g = ((gramSeminorm A).dualNorm g : EReal) :=
  (gramSeminorm A).extendedDual_eq_dualNorm g

end EuclideanSpace
