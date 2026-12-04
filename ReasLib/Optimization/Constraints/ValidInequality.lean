/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valid linear inequalities

A dot-product upper bound is valid on a set if it holds at every point.
Validity is equivalent on a set and its convex hull, and a valid upper
bound on a nonempty set has nonpositive slope along its recession
directions. On the nonnegative orthant, decreasing coefficients and
increasing the bound preserves validity. This also gives a common
inequality on a union using the coefficientwise minimum and the larger
right-hand side.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.8 and 5.1.
-/

open scoped BigOperators Matrix

public section

/-- A linear inequality `c ⬝ᵥ x ≤ δ` is valid for `P` when it holds for every point `x ∈ P`. -/
def is_valid_inequality {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (c : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ι → ℝ⦄, x ∈ P → c ⬝ᵥ x ≤ δ

/-- The validity predicate unfolds to its pointwise inequality condition on `P`. -/
theorem is_valid_inequality_iff
    {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {c : ι → ℝ} {δ : ℝ} :
    is_valid_inequality P c δ ↔ ∀ ⦃x : ι → ℝ⦄, x ∈ P → c ⬝ᵥ x ≤ δ := by
  rfl

/-- A linear inequality `α ⬝ᵥ x ≤ β` is valid on the convex hull of `S` if and only if it is
valid on `S`. -/
lemma is_valid_inequality_convexHull_iff
    {n : ℕ}
    {S : Set (Fin n → ℝ)}
    {α : Fin n → ℝ}
    {β : ℝ} :
    is_valid_inequality (convexHull ℝ S) α β ↔ is_valid_inequality S α β := by
  constructor
  · -- Any inequality valid on the convex hull is valid on the original set by inclusion.
    intro hvalid
    rw [is_valid_inequality_iff] at hvalid ⊢
    intro x hx
    exact hvalid (subset_convexHull ℝ S hx)
  · -- Conversely, the feasible halfspace is convex, so it contains the whole convex hull.
    intro hvalid
    rw [is_valid_inequality_iff] at hvalid ⊢
    intro x hx
    have hsubset : S ⊆ {y : Fin n → ℝ | α ⬝ᵥ y ≤ β} := by
      intro y hy
      exact hvalid hy
    have hhalfspace :
        Convex ℝ {y : Fin n → ℝ | α ⬝ᵥ y ≤ β} := by
      intro u hu v hv a c ha hc hac
      have hu' : α ⬝ᵥ u ≤ β := by
        simpa using hu
      have hv' : α ⬝ᵥ v ≤ β := by
        simpa using hv
      calc
        α ⬝ᵥ (a • u + c • v) = a * (α ⬝ᵥ u) + c * (α ⬝ᵥ v) := by
          simp [dotProduct, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
        _ ≤ a * β + c * β := by
          have hau : a * (α ⬝ᵥ u) ≤ a * β := by
            nlinarith [hu', ha]
          have hcv : c * (α ⬝ᵥ v) ≤ c * β := by
            nlinarith [hv', hc]
          linarith
        _ = β := by
          calc
            a * β + c * β = (a + c) * β := by ring
            _ = β := by rw [hac, one_mul]
    exact convexHull_min hsubset hhalfspace hx

/-- The lower bound `β ≤ α ⬝ᵥ x` holds throughout `P` if and only if the upper bound
`(-α) ⬝ᵥ x ≤ -β` is valid on `P`. -/
theorem valid_ge_inequality_iff_is_valid_inequality_neg
    {n : ℕ} {P : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} :
    (∀ ⦃x : Fin n → ℝ⦄, x ∈ P → β ≤ α ⬝ᵥ x) ↔ is_valid_inequality P (-α) (-β) := by
  rw [is_valid_inequality_iff]
  simp only [neg_dotProduct, neg_le_neg_iff]

namespace is_valid_inequality

/-- On a set `P` in the nonnegative orthant, decreasing the coefficients pointwise
and increasing the right-hand side preserves validity. -/
theorem weaken_of_nonneg
    {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {c c' : ι → ℝ} {δ δ' : ℝ}
    (hvalid : is_valid_inequality P c δ) (hP : P ⊆ Set.Ici (0 : ι → ℝ))
    (hc : c' ≤ c) (hδ : δ ≤ δ') : is_valid_inequality P c' δ' := by
  rw [is_valid_inequality_iff] at hvalid ⊢
  intro x hx
  calc
    c' ⬝ᵥ x ≤ c ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hc (hP hx)
    _ ≤ δ := hvalid hx
    _ ≤ δ' := hδ

/-- If `α1 ⬝ᵥ x ≤ α0_1` is valid on `S1` and `α2 ⬝ᵥ x ≤ α0_2` is valid on `S2`,
with both sets in the nonnegative orthant, then the inequality with the coordinatewise
minimum of the coefficients and the maximum of the bounds is valid on `S1 ∪ S2`. -/
theorem union_min_max
    {n : ℕ}
    {S1 S2 : Set (Fin n → ℝ)}
    {α1 α2 : Fin n → ℝ}
    {α0_1 α0_2 : ℝ}
    (hS1_nonneg : S1 ⊆ Set.Ici (0 : Fin n → ℝ))
    (hS2_nonneg : S2 ⊆ Set.Ici (0 : Fin n → ℝ))
    (hvalid1 : is_valid_inequality S1 α1 α0_1)
    (hvalid2 : is_valid_inequality S2 α2 α0_2) :
    is_valid_inequality (S1 ∪ S2) (fun j ↦ min (α1 j) (α2 j)) (max α0_1 α0_2) := by
  rw [is_valid_inequality_iff]
  intro x hx
  rcases hx with hx1 | hx2
  · -- The coordinatewise minimum is dominated by the coefficients on `S1`.
    have hmin : (fun j ↦ min (α1 j) (α2 j)) ≤ α1 := fun j ↦ min_le_left (α1 j) (α2 j)
    exact is_valid_inequality_iff.mp
      (hvalid1.weaken_of_nonneg hS1_nonneg hmin (le_max_left α0_1 α0_2)) hx1
  · -- The coordinatewise minimum is dominated by the coefficients on `S2`.
    have hmin : (fun j ↦ min (α1 j) (α2 j)) ≤ α2 := fun j ↦ min_le_right (α1 j) (α2 j)
    exact is_valid_inequality_iff.mp
      (hvalid2.weaken_of_nonneg hS2_nonneg hmin (le_max_right α0_1 α0_2)) hx2

end is_valid_inequality
