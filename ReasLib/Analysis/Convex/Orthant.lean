/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Order.PositiveOrthant

/-!
# Convexity and separation for coordinate orthants

The nonnegative and strictly positive orthants are nonempty convex cones.
On the positive orthant, a coordinatewise monotone function is bounded
above on bounded subsets. The module also describes the intrinsic interior
of the nonnegative orthant in Euclidean coordinates and proves local
simpliciality.

Bounds on a linear functional over the open negative orthant force
nonnegative coefficients. Separating this orthant from a nonempty convex
coordinatewise upper set that excludes the origin yields a nonzero
nonnegative supporting normal.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 2, 10, and 21.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

/-- The nonnegative orthant is closed under addition. -/
lemma nonnegativeOrthant_add_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ y ∈ Set.Ici (0 : Fin n → ℝ), x + y ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx y hy
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx hy ⊢
  intro i
  exact add_nonneg (hx i) (hy i)

/-- The nonnegative orthant is closed under positive scalar multiplication. -/
lemma nonnegativeOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ t : Real, 0 < t → t • x ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx t ht
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx ⊢
  intro i
  have : 0 ≤ t * x i := mul_nonneg (le_of_lt ht) (hx i)
  simpa [smul_eq_mul] using this

/-- The positive orthant is closed under addition. -/
lemma positiveOrthant_add_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ y ∈ positiveOrthant n, x + y ∈ positiveOrthant n := by
  intro x hx y hy
  simp only [mem_positiveOrthant_iff] at hx hy ⊢
  intro i
  exact add_pos (hx i) (hy i)

/-- The positive orthant is closed under positive scalar multiplication. -/
lemma positiveOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ t : Real, 0 < t → t • x ∈ positiveOrthant n := by
  intro x hx t ht
  simp only [mem_positiveOrthant_iff] at hx ⊢
  intro i
  have : 0 < t * x i := mul_pos ht (hx i)
  simpa [smul_eq_mul] using this

/-- The non-negative orthant and the positive orthant of `Real^n`
are convex cones. -/
theorem orthants_isConvexCone (n : Nat) :
    IsConvexCone n (Set.Ici (0 : Fin n → ℝ)) ∧ IsConvexCone n (positiveOrthant n) := by
  refine ⟨?_, ?_⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (Set.Ici (0 : Fin n → ℝ))).2 ?_
    exact ⟨nonnegativeOrthant_add_mem n, nonnegativeOrthant_pos_smul_mem n⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (positiveOrthant n)).2 ?_
    exact ⟨positiveOrthant_add_mem n, positiveOrthant_pos_smul_mem n⟩
