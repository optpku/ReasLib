/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.AffineMap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Objective bounds from affine lower models

The minimum of an affine lower model on a feasible set is a lower
bound on the infimum of the objective. An objective value within a
given additive error of that model minimum satisfies the same bound
relative to the objective infimum, or to the objective minimum when
it is attained. A convex combination of affine minorants supplies
another lower model to which these bounds apply.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*
  (2018), Chapter 3.
-/

public section

open scoped BigOperators

universe u v

namespace AffineMap

variable {ι : Type v} [Fintype ι]
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Suppose `model` lies below `f` on `P` and `model xAgg` is its least value on `P`.
Then `f xN ≤ model xAgg + rN` implies `f xN ≤ sInf (f '' P) + rN`. -/
theorem le_csInf_add_of_lower_model
    {P : Set E} {f : E → ℝ} (model : E →ᵃ[ℝ] ℝ)
    (h_lower : ∀ x, x ∈ P → model x ≤ f x)
    {xAgg xN : E} {rN : ℝ}
    (hmodel_min : IsLeast (model '' P) (model xAgg))
    (happrox : f xN ≤ model xAgg + rN) :
    f xN ≤ sInf (f '' P) + rN := by
  obtain ⟨x₀, hx₀, _⟩ := hmodel_min.1
  have h_nonempty : Set.Nonempty (f '' P) := ⟨f x₀, ⟨x₀, hx₀, rfl⟩⟩
  have hmodel_le_sInf : model xAgg ≤ sInf (f '' P) := by
    refine le_csInf h_nonempty ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hmodel_min.2 ⟨x, hx, rfl⟩).trans (h_lower x hx)
  calc
    f xN ≤ model xAgg + rN := happrox
    _ ≤ sInf (f '' P) + rN := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hmodel_le_sInf rN

/-- The weighted sum of affine minorants `ℓ i` of `f` on `P` is a lower model when the weights
are nonnegative and sum to one. If its value at `xAgg` is its least value on `P` and `f xN`
is bounded above by that value plus `rN`, then `f xN ≤ sInf (f '' P) + rN`. -/
theorem le_csInf_add_of_sum_smul_lower_model
    {P : Set E} {f : E → ℝ}
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (h_lower : ∀ i x, x ∈ P → ℓ i x ≤ f x)
    {xAgg xN : E} {rN : ℝ}
    (hagg_min : IsLeast (((∑ i, α i • ℓ i : E →ᵃ[ℝ] ℝ) '' P)) ((∑ i, α i • ℓ i) xAgg))
    (happrox : f xN ≤ (∑ i, α i • ℓ i) xAgg + rN) :
    f xN ≤ sInf (f '' P) + rN := by
  have h_model_lower :
      ∀ x, x ∈ P → (∑ i, α i • ℓ i) x ≤ f x := by
    intro x hx
    calc
      (∑ i, α i • ℓ i) x = ∑ i, α i * ℓ i x := sum_smul_apply α ℓ x
      _ ≤ ∑ i, α i * f x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (h_lower i x hx) (hα_nonneg i)
      _ = (∑ i, α i) * f x := by rw [Finset.sum_mul]
      _ = f x := by rw [hα_sum, one_mul]
  exact
    le_csInf_add_of_lower_model
      (∑ i, α i • ℓ i) h_model_lower hagg_min happrox

/-- Suppose `model` lies below `f` on `P` and `model xAgg` is its least value on `P`.
If `f xN ≤ model xAgg + rN` and `f xStar` is the least value of `f` on `P`, then
`f xN ≤ f xStar + rN`. -/
theorem le_min_add_of_lower_model
    {P : Set E} {f : E → ℝ} (model : E →ᵃ[ℝ] ℝ)
    (h_lower : ∀ x, x ∈ P → model x ≤ f x)
    {xAgg xN xStar : E} {rN : ℝ}
    (hmodel_min : IsLeast (model '' P) (model xAgg))
    (happrox : f xN ≤ model xAgg + rN)
    (hf_min : IsLeast (f '' P) (f xStar)) :
    f xN ≤ f xStar + rN := by
  simpa [hf_min.csInf_eq] using
    le_csInf_add_of_lower_model model h_lower hmodel_min happrox

/-- Suppose the affine minorants `ℓ i` of `f` on `P` have nonnegative weights summing to one.
If their weighted sum has its least value on `P` at the value it takes at `xAgg` and `f xN`
is bounded above by that value plus `rN`, then `f xN ≤ f xStar + rN` whenever `f xStar` is
the least value of `f` on `P`. -/
theorem le_min_add_of_sum_smul_lower_model
    {P : Set E} {f : E → ℝ}
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (h_lower : ∀ i x, x ∈ P → ℓ i x ≤ f x)
    {xAgg xN xStar : E} {rN : ℝ}
    (hagg_min : IsLeast (((∑ i, α i • ℓ i : E →ᵃ[ℝ] ℝ) '' P)) ((∑ i, α i • ℓ i) xAgg))
    (happrox : f xN ≤ (∑ i, α i • ℓ i) xAgg + rN)
    (hf_min : IsLeast (f '' P) (f xStar)) :
    f xN ≤ f xStar + rN := by
  simpa [hf_min.csInf_eq] using
    le_csInf_add_of_sum_smul_lower_model
      α ℓ hα_nonneg hα_sum h_lower hagg_min happrox

end AffineMap
