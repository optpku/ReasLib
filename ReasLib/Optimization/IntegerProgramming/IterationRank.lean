/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.IntegerProgramming.IntegerHull
import Mathlib.Data.Nat.Find

/-!
# Ranks under iterated closures

Relative to a closure operator, the rank of an inequality valid on the integer
hull is the first iterate on which the inequality is valid. The rank of the
polyhedron is the first iterate that equals the integer hull. These definitions
use an arbitrary set operator, and whenever an iterate reaches the integer hull,
the least such index gives a polyhedron rank.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

public section

namespace IterationRank

variable {n : ℕ}

/-- The iterate rank of an inequality valid on the integer hull of `P` is the first
index at which the inequality is valid on an iterate of `P` under `closure`. -/
structure IsInequalityRank
    (closure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P : Set (Fin n → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (t : ℕ) : Prop where
  /-- The inequality is valid for the pure-integer hull of `P`. -/
  valid_on_integer_hull : is_valid_inequality (IntegerHull.hull P) α β
  /-- The inequality is valid for the `t`th iterate of `P`. -/
  valid_on_iterate : is_valid_inequality (closure^[t] P) α β
  /-- No smaller iterate of `P` already satisfies the inequality. -/
  minimal :
    ∀ ⦃j : ℕ⦄, j < t → ¬ is_valid_inequality (closure^[j] P) α β

/-- If the inequality is valid on the integer hull of `P` and `t` is the least
index at which it is valid on an iterate of `P`, then its iterate rank is `t`. -/
def IsInequalityRank.ofIsLeast
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    {α : Fin n → ℝ} {β : ℝ} {t : ℕ}
    (hullValid : is_valid_inequality (IntegerHull.hull P) α β)
    (ht : IsLeast {j : ℕ | is_valid_inequality (closure^[j] P) α β} t) :
    IsInequalityRank closure P α β t := by
  refine ⟨hullValid, ht.1, ?_⟩
  intro j hj hvalid
  exact (not_le_of_gt hj) (ht.2 hvalid)

/-- Proofs of `IsInequalityRank closure P α β t` are subsingletons because this is a
proposition. -/
theorem IsInequalityRank.subsingleton
    (closure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P : Set (Fin n → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (t : ℕ) :
    Subsingleton (IsInequalityRank closure P α β t) :=
  inferInstance

/-- `IsInequalityRank` unfolds to validity on the integer hull of `P`, validity on the `t`th iterate,
and minimality of `t`. -/
theorem isInequalityRank_iff
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)}
    {α : Fin n → ℝ}
    {β : ℝ}
    {t : ℕ} :
    IsInequalityRank closure P α β t ↔
      is_valid_inequality (IntegerHull.hull P) α β ∧
        is_valid_inequality (closure^[t] P) α β ∧
          ∀ ⦃j : ℕ⦄, j < t → ¬ is_valid_inequality (closure^[j] P) α β := by
  constructor
  · intro ht
    exact ⟨ht.valid_on_integer_hull, ht.valid_on_iterate, ht.minimal⟩
  · rintro ⟨hinteger, hvalid, hminimal⟩
    exact ⟨hinteger, hvalid, hminimal⟩

/-- If `t` is the iterate rank of `α x ≤ β`, then the inequality is not valid on any earlier
iterate of `P`. -/
theorem IsInequalityRank.not_valid_on_iterate
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)}
    {α : Fin n → ℝ}
    {β : ℝ}
    {t j : ℕ}
    (ht : IsInequalityRank closure P α β t)
    (hj : j < t) :
    ¬ is_valid_inequality (closure^[j] P) α β :=
  ht.minimal hj

/-- The iterate rank of `P` is the first index at which its iterate under `closure`
equals its integer hull. -/
structure IsPolyhedronRank
    (closure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P : Set (Fin n → ℝ))
    (t : ℕ) : Prop where
  /-- The `t`th iterate of `P` is the pure-integer hull of `P`. -/
  eq_integer_hull :
    (closure^[t] P) = IntegerHull.hull P
  /-- No smaller iterate of `P` is already the integer hull. -/
  minimal :
    ∀ ⦃j : ℕ⦄, j < t → (closure^[j] P) ≠ IntegerHull.hull P

/-- If `t` is the least index at which an iterate of `P` equals its integer hull,
then the iterate rank of `P` is `t`. -/
def IsPolyhedronRank.ofIsLeast
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)} {P : Set (Fin n → ℝ)} {t : ℕ}
    (ht : IsLeast {j : ℕ | (closure^[j] P) = IntegerHull.hull P} t) :
    IsPolyhedronRank closure P t := by
  refine ⟨ht.1, ?_⟩
  intro j hj heq
  exact (not_le_of_gt hj) (ht.2 heq)

/-- If some iterate of `P` under `closure` equals the integer hull of `P`, there is a least
attaining index and hence an iterate rank. -/
theorem exists_polyhedron_rank_of_attainment
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (h : ∃ t : ℕ, (closure^[t]) P = IntegerHull.hull P) :
    ∃ t : ℕ, IsPolyhedronRank closure P t := by
  classical
  refine ⟨Nat.find h, IsPolyhedronRank.ofIsLeast ⟨Nat.find_spec h, ?_⟩⟩
  intro j hj
  exact Nat.find_min' h hj

/-- Proofs of `IsPolyhedronRank closure P t` are subsingletons because this is a
proposition. -/
theorem IsPolyhedronRank.subsingleton
    (closure : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (P : Set (Fin n → ℝ))
    (t : ℕ) :
    Subsingleton (IsPolyhedronRank closure P t) :=
  inferInstance

/-- `IsPolyhedronRank` unfolds to attainment of the integer hull at the `t`th
iterate together with minimality of `t`. -/
theorem isPolyhedronRank_iff
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)}
    {t : ℕ} :
    IsPolyhedronRank closure P t ↔
      (closure^[t] P) = IntegerHull.hull P ∧
        ∀ ⦃j : ℕ⦄, j < t → (closure^[j] P) ≠ IntegerHull.hull P := by
  constructor
  · intro ht
    exact ⟨ht.eq_integer_hull, ht.minimal⟩
  · rintro ⟨heq, hminimal⟩
    exact ⟨heq, hminimal⟩

/-- If `t` is the iterate rank of `P`, then no earlier iterate equals the integer hull of `P`. -/
theorem IsPolyhedronRank.not_eq_integer_hull
    {closure : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)}
    {t j : ℕ}
    (ht : IsPolyhedronRank closure P t)
    (hj : j < t) :
    (closure^[j] P) ≠ IntegerHull.hull P :=
  ht.minimal hj

end IterationRank
