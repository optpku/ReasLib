/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Optimization.Constraints.ValidInequality

/-!
# Split rank of sets and inequalities

The split rank of a set is the first iterate of a given split-closure operator
that reaches the convex hull of the reference set. An inequality valid on that
reference hull has split rank `k` when it is valid on the `k`th iterate and
fails on every earlier iterate.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.3.
-/

public section

variable {n : ℕ}

/-- A natural number is the split rank of a set when its iterate first reaches the convex hull of the reference set. -/
structure is_split_rank_of_set
    (splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P S : Set (Fin n → ℝ))
    (k : ℕ) : Prop where
  eq_convex_hull : splitClosure^[k] P = convexHull ℝ S
  minimal : ∀ ⦃j : ℕ⦄, j < k → splitClosure^[j] P ≠ convexHull ℝ S

/-- Construct set split-rank evidence from attainment at `k` and minimality of earlier iterates. -/
def is_split_rank_of_set.mk'
    (splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P S : Set (Fin n → ℝ)) (k : ℕ)
    (heq : splitClosure^[k] P = convexHull ℝ S)
    (hminimal : ∀ ⦃j : ℕ⦄, j < k → splitClosure^[j] P ≠ convexHull ℝ S) :
    is_split_rank_of_set splitClosure P S k :=
  ⟨heq, hminimal⟩

/-- The split-rank set condition is equivalent to its attainment and minimality fields. -/
theorem is_split_rank_of_set_iff
    {splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P S : Set (Fin n → ℝ)} {k : ℕ} :
    is_split_rank_of_set splitClosure P S k ↔
      splitClosure^[k] P = convexHull ℝ S ∧
        ∀ ⦃j : ℕ⦄, j < k → splitClosure^[j] P ≠ convexHull ℝ S := by
  constructor
  · intro hk
    exact ⟨hk.eq_convex_hull, hk.minimal⟩
  · rintro ⟨heq, hminimal⟩
    exact ⟨heq, hminimal⟩

/-- A split-rank set has no earlier iterate equal to its target convex hull. -/
theorem is_split_rank_of_set.not_eq_convex_hull
    {splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P S : Set (Fin n → ℝ)} {k j : ℕ}
    (hk : is_split_rank_of_set splitClosure P S k)
    (hj : j < k) :
    splitClosure^[j] P ≠ convexHull ℝ S :=
  hk.minimal hj

/-- A natural number is the split rank of an inequality when validity first appears at that iterate while holding on the target convex hull. -/
structure is_split_rank_of_inequality
    (splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P S : Set (Fin n → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (k : ℕ) : Prop where
  valid_on_convex_hull : is_valid_inequality (convexHull ℝ S) α β
  valid_on_iterate : is_valid_inequality (splitClosure^[k] P) α β
  minimal : ∀ ⦃j : ℕ⦄, j < k → ¬ is_valid_inequality (splitClosure^[j] P) α β

/-- Construct inequality split-rank evidence from target and iterate validity and earlier failure. -/
def is_split_rank_of_inequality.mk'
    (splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) (k : ℕ)
    (hconv : is_valid_inequality (convexHull ℝ S) α β)
    (hiter : is_valid_inequality (splitClosure^[k] P) α β)
    (hminimal : ∀ ⦃j : ℕ⦄, j < k → ¬ is_valid_inequality (splitClosure^[j] P) α β) :
    is_split_rank_of_inequality splitClosure P S α β k :=
  ⟨hconv, hiter, hminimal⟩

/-- The split-rank inequality condition is equivalent to its three validity and minimality fields. -/
theorem is_split_rank_of_inequality_iff
    {splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} {k : ℕ} :
    is_split_rank_of_inequality splitClosure P S α β k ↔
      is_valid_inequality (convexHull ℝ S) α β ∧
        is_valid_inequality (splitClosure^[k] P) α β ∧
          ∀ ⦃j : ℕ⦄, j < k → ¬ is_valid_inequality (splitClosure^[j] P) α β := by
  constructor
  · intro hk
    exact ⟨hk.valid_on_convex_hull, hk.valid_on_iterate, hk.minimal⟩
  · rintro ⟨hconv, hiter, hminimal⟩
    exact ⟨hconv, hiter, hminimal⟩

/-- A split-rank inequality is invalid on every earlier split-closure iterate. -/
theorem is_split_rank_of_inequality.not_valid_on_iterate
    {splitClosure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} {k j : ℕ}
    (hk : is_split_rank_of_inequality splitClosure P S α β k)
    (hj : j < k) :
    ¬ is_valid_inequality (splitClosure^[j] P) α β :=
  hk.minimal hj

end
