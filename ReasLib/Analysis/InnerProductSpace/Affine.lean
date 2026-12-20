/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Affine maps from shifted inner products

A real inner-product functional and a continuous linear map give a continuous
affine product map `x ↦ (⟪x, u⟫ - ρ, L x - r)`. The module gives its evaluation
formula, its linear part and its translation at zero. For a complete domain,
the scalar component of the linear part can also be written using the Riesz
dual map.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open scoped InnerProductSpace

namespace InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The continuous affine map with components `⟪x, u⟫_ℝ - ρ` and `L x - r`,
obtained by translating the product of the inner functional and `L`. -/
noncomputable def innerProdAffine (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) :
    H →ᴬ[ℝ] (ℝ × K) :=
  ((innerSL ℝ u).prod L).toContinuousAffineMap - ContinuousAffineMap.const ℝ H (ρ, r)

/-- The translated product map evaluates to the shifted inner product and the shifted value of
the continuous linear map. -/
@[simp] theorem innerProdAffine_apply (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) (x : H) :
    innerProdAffine L r u ρ x = (⟪x, u⟫_ℝ - ρ, L x - r) := by
  change (⟪u, x⟫_ℝ - ρ, L x - r) = _
  rw [real_inner_comm]

/-- The map `x ↦ (⟪x, u⟫_ℝ - ρ, L x - r)` is continuous. -/
theorem continuous_innerProd_sub (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) :
    Continuous (fun x : H ↦ (⟪x, u⟫_ℝ - ρ, L x - r)) := by
  have hA : (innerProdAffine L r u ρ : H → ℝ × K) =
      (fun x : H ↦ (⟪x, u⟫_ℝ - ρ, L x - r)) :=
    funext (innerProdAffine_apply L r u ρ)
  rw [← hA]
  exact (innerProdAffine L r u ρ).continuous

/-- The shifted pair `(⟪x, u⟫_ℝ - ρ, L x - r)` splits into the product of the inner
functional and `L` evaluated at `x -ᵥ 0`, translated by the value of the pair at zero. -/
theorem innerProd_sub_eq_innerSL_vadd
    (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) :
    ∀ x : H,
      (fun y : H ↦ (⟪y, u⟫_ℝ - ρ, L y - r)) x =
        (((innerSL ℝ u).toLinearMap.prod L.toLinearMap) (x -ᵥ (0 : H))) +ᵥ
          (fun y : H ↦ (⟪y, u⟫_ℝ - ρ, L y - r)) 0 := by
  intro x
  simp [vsub_eq_sub, vadd_eq_add, LinearMap.prod_apply, sub_eq_add_neg, real_inner_comm x u]

/-- The shifted inner-product and linear map splits into the product linear part, evaluated
at `x -ᵥ 0`, and its value at the origin. -/
theorem innerProd_sub_eq_linear_vadd [CompleteSpace H]
    (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) :
    ∀ x : H,
      (fun y : H ↦ (⟪y, u⟫_ℝ - ρ, L y - r)) x =
        (((InnerProductSpace.toDual ℝ H u).toLinearMap.prod L.toLinearMap) (x -ᵥ (0 : H))) +ᵥ
          (fun y : H ↦ (⟪y, u⟫_ℝ - ρ, L y - r)) 0 := by
  intro x
  simp [vsub_eq_sub, vadd_eq_add, LinearMap.prod_apply, sub_eq_add_neg,
    InnerProductSpace.toDual_apply_apply, real_inner_comm x u]

/-- The map `x ↦ (⟪x, u⟫_ℝ - ρ, L x - r)` is the underlying function of an affine map. -/
theorem exists_affineMap_innerProd_sub (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ) :
    ∃ A : H →ᵃ[ℝ] (ℝ × K), (A : H → (ℝ × K)) = fun x ↦ (⟪x, u⟫_ℝ - ρ, L x - r) :=
  ⟨(innerProdAffine L r u ρ).toAffineMap, funext (innerProdAffine_apply L r u ρ)⟩

end InnerProductSpace
