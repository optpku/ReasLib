/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

@[expose] public section

/-! Feasible sets for integer knapsack constraints. -/


/-- The integer knapsack set of vectors with coordinatewise nonnegative entries
and weighted real sum at most the capacity. -/
def integer_knapsack_set
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ)
    (b : ℝ) : Set (ι → ℤ) :=
  {x | (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, a i * (x i : ℝ) ≤ b}

/-- Membership in an integer knapsack set is equivalent to coordinatewise
nonnegativity together with the weighted capacity inequality. -/
theorem mem_integer_knapsack_set_iff
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ)
    (b : ℝ)
    (x : ι → ℤ) :
    x ∈ integer_knapsack_set a b ↔
      (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, a i * (x i : ℝ) ≤ b := by
  rfl

/-- The `0`--`1` knapsack set of real-valued vectors with weighted sum at most the capacity. -/
def zero_one_knapsack_set
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ)
    (b : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i : ι, x i = 0 ∨ x i = 1) ∧ ∑ i : ι, a i * x i ≤ b}

/-- Membership in the real `0`--`1` knapsack set is equivalent to binary coordinates and the weighted capacity inequality. -/
theorem mem_zero_one_knapsack_set_iff
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ)
    (b : ℝ)
    (x : ι → ℝ) :
    x ∈ zero_one_knapsack_set a b ↔
      (∀ i : ι, x i = 0 ∨ x i = 1) ∧ ∑ i : ι, a i * x i ≤ b := by
  rfl


/-- A natural assignment belongs to the real `0`--`1` knapsack set after casting the assignment,
weights, and capacity exactly when its coordinates are binary and its natural weighted sum
is at most the capacity. -/
theorem mem_zero_one_knapsack_set_natCast_iff
    {ι : Type*} [Fintype ι] (a x : ι → ℕ) (b : ℕ) :
    ((∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, a i * x i ≤ b) ↔
      (fun i ↦ (x i : ℝ)) ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff]
  have hweight :
      (∑ i, a i * x i ≤ b) ↔ ∑ i, (a i : ℝ) * (x i : ℝ) ≤ (b : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using
      (Nat.cast_le (α := ℝ) (m := ∑ i, a i * x i) (n := b)).symm
  rw [← hweight]
  constructor
  · rintro ⟨hbin, hle⟩
    exact ⟨fun i ↦ (hbin i).imp (by intro h; exact_mod_cast h)
      (by intro h; exact_mod_cast h), hle⟩
  · rintro ⟨hbin, hle⟩
    exact ⟨fun i ↦ (hbin i).imp (by intro h; exact_mod_cast h)
      (by intro h; exact_mod_cast h), hle⟩


universe u

variable {ι : Type u}

/-- A finite subset `C` is a cover when the total weight on `C` exceeds the knapsack capacity. -/
class IsKnapsackCover
    (weights : ι → ℕ) (capacity : ℕ) (C : Finset ι) : Prop where
  /-- The total weight on the cover is larger than the capacity. -/
  sum_gt_capacity : capacity < C.sum weights

/-- `IsKnapsackCover weights capacity C` unfolds to the overweight inequality on `C`. -/
theorem isKnapsackCover_iff
    (weights : ι → ℕ) (capacity : ℕ) (C : Finset ι) :
    IsKnapsackCover weights capacity C ↔ capacity < C.sum weights := by
  constructor
  · intro h
    exact h.sum_gt_capacity
  · intro h
    exact ⟨h⟩

variable [DecidableEq ι]

/-- A cover is minimal when removing any chosen index makes the remaining weight sum feasible. -/
class IsMinimalKnapsackCover
    (weights : ι → ℕ) (capacity : ℕ) (C : Finset ι) : Prop
    extends IsKnapsackCover weights capacity C where
  /-- Erasing any selected index from a minimal cover yields a feasible weight sum. -/
  erase_sum_le : ∀ i ∈ C, (C.erase i).sum weights ≤ capacity

/-- An `IsMinimalKnapsackCover` instance canonically supplies the underlying cover. -/
instance isMinimalKnapsackCover_to_isKnapsackCover
    (weights : ι → ℕ) (capacity : ℕ) (C : Finset ι)
    [h : IsMinimalKnapsackCover weights capacity C] :
    IsKnapsackCover weights capacity C :=
  h.toIsKnapsackCover

/-- `IsMinimalKnapsackCover weights capacity C` means that `C` is a cover and every single-index
 erasure satisfies the capacity bound. -/
theorem isMinimalKnapsackCover_iff
    (weights : ι → ℕ) (capacity : ℕ) (C : Finset ι) :
    IsMinimalKnapsackCover weights capacity C ↔
      IsKnapsackCover weights capacity C ∧
        ∀ i ∈ C, (C.erase i).sum weights ≤ capacity := by
  constructor
  · intro h
    exact ⟨h.toIsKnapsackCover, h.erase_sum_le⟩
  · rintro ⟨hCover, hErase⟩
    exact { toIsKnapsackCover := hCover, erase_sum_le := hErase }

/-- The excess of a minimal cover over capacity is at most the weight of any member of the cover. -/
theorem IsMinimalKnapsackCover.excess_le_weight
    {n : ℕ}
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (h : Fin n)
    (hhC : h ∈ C) :
    C.sum a - b ≤ a h := by
  -- Rewrite the full cover sum as the erased sum plus the pivot weight.
  have hsum_le : C.sum a ≤ b + a h := by
    calc
      C.sum a = (C.erase h).sum a + a h := by
        rw [(Finset.sum_erase_add (s := C) (a := h) (f := a) hhC).symm]
      _ ≤ b + a h := Nat.add_le_add_right (hC.erase_sum_le h hhC) (a h)
  omega

/-- Every member of a minimal knapsack cover has positive weight. -/
theorem IsMinimalKnapsackCover.weight_pos_of_mem
    {n : ℕ}
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (h : Fin n)
    (hhC : h ∈ C) :
    0 < a h := by
  -- The cover excess is positive for every cover, and minimality bounds it by `a h`.
  have hexcess_pos : 0 < C.sum a - b := Nat.sub_pos_of_lt hC.sum_gt_capacity
  have hexcess_le : C.sum a - b ≤ a h :=
    IsMinimalKnapsackCover.excess_le_weight a b C hC h hhC
  omega

namespace IsKnapsackCover

/-- Every knapsack cover contains a minimal knapsack cover. -/
theorem exists_isMinimalKnapsackCover_subset
    {weights : ι → ℕ} {capacity : ℕ} {J : Finset ι}
    (hJCover : IsKnapsackCover weights capacity J) :
    ∃ C ⊆ J, IsMinimalKnapsackCover weights capacity C := by
  let candidates : Finset (Finset ι) :=
    J.powerset.filter (fun C ↦ capacity < C.sum weights)
  have hCandidatesNonempty : candidates.Nonempty := by
    refine ⟨J, ?_⟩
    refine Finset.mem_filter.mpr ?_
    exact ⟨Finset.mem_powerset.mpr (fun _ h ↦ h),
      (isKnapsackCover_iff weights capacity J).mp hJCover⟩
  obtain ⟨C, hCmem, hCmin⟩ :=
    Finset.exists_min_image candidates Finset.card hCandidatesNonempty
  have hCsubset : C ⊆ J :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
  have hCCover : IsKnapsackCover weights capacity C :=
    (isKnapsackCover_iff weights capacity C).2 (Finset.mem_filter.mp hCmem).2
  refine ⟨C, hCsubset, ?_⟩
  refine (isMinimalKnapsackCover_iff weights capacity C).2 ⟨hCCover, ?_⟩
  intro i hi
  by_contra hEraseLe
  have hEraseMem : C.erase i ∈ candidates := by
    refine Finset.mem_filter.mpr ?_
    exact ⟨Finset.mem_powerset.mpr (fun j hj ↦
      hCsubset ((Finset.erase_subset i C) hj)), lt_of_not_ge hEraseLe⟩
  have hCardLe : C.card ≤ (C.erase i).card := hCmin (C.erase i) hEraseMem
  have hCardLt : (C.erase i).card < C.card := Finset.card_erase_lt_of_mem hi
  exact (Nat.not_le_of_lt hCardLt) hCardLe

end IsKnapsackCover

/-- The right-hand side `|C| - 1` of the cover inequality attached to `C`. -/
def cover_inequality_rhs (C : Finset ι) : ℝ :=
  (C.card : ℝ) - 1

/-- `cover_inequality_rhs C` unfolds to `(C.card : ℝ) - 1`. -/
theorem cover_inequality_rhs_eq
    (C : Finset ι) :
    cover_inequality_rhs C = (C.card : ℝ) - 1 := by
  rfl
