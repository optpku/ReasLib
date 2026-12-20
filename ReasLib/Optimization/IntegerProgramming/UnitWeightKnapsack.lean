/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import ReasLib.Optimization.IntegerProgramming.Knapsack

/-!
# Minimal covers for a unit-weight knapsack

With `2m` unit-weight items and capacity `m - 1` for `m > 0`, the minimal covers
are exactly the subsets of size `m`. The number of minimal covers is therefore
`choose (2m) m`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

public section

open scoped BigOperators

namespace UnitWeightKnapsack

universe u

/-- The unit-weight family on the `2 * m` finite index set. -/
def unitWeightKnapsackWeights (m : ℕ) : Fin (2 * m) → ℕ :=
  fun _ ↦ 1

/-- The capacity paired with the positive-size unit-weight family. -/
def unitWeightKnapsackCapacity (m : ℕ) : ℕ :=
  m - 1

/-- Summing the unit weights over a finset gives its cardinality. -/
lemma unitWeightKnapsackWeights_sum_eq_card
    (m : ℕ) (C : Finset (Fin (2 * m))) :
    C.sum (unitWeightKnapsackWeights m) = C.card := by
  change C.sum (fun _ => (1 : ℕ)) = C.card
  exact (Finset.card_eq_sum_ones C).symm

/-- For positive `m`, the minimal covers of the unit-weight family are exactly
the finsets with cardinality `m`. -/
theorem minimalUnitWeightKnapsackCover_iff_card
    (m : ℕ) (hm : 0 < m) (C : Finset (Fin (2 * m))) :
    IsMinimalKnapsackCover
        (unitWeightKnapsackWeights m)
        (unitWeightKnapsackCapacity m)
        C ↔
      C.card = m := by
  rw [isMinimalKnapsackCover_iff, isKnapsackCover_iff]
  constructor
  · intro hMinimal
    rcases hMinimal with ⟨hCover, hErase⟩
    rw [unitWeightKnapsackCapacity,
      unitWeightKnapsackWeights_sum_eq_card] at hCover
    have hCardLower : m ≤ C.card := by
      omega
    have hCardPos : 0 < C.card := lt_of_lt_of_le hm hCardLower
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hCardPos
    have hEraseLe := hErase i hi
    rw [unitWeightKnapsackWeights_sum_eq_card,
      unitWeightKnapsackCapacity,
      Finset.card_erase_of_mem hi] at hEraseLe
    omega
  · intro hCard
    constructor
    · rw [unitWeightKnapsackCapacity,
        unitWeightKnapsackWeights_sum_eq_card, hCard]
      omega
    · intro i hi
      rw [unitWeightKnapsackWeights_sum_eq_card,
        unitWeightKnapsackCapacity,
        Finset.card_erase_of_mem hi, hCard]

/-- The positive-size unit-weight family has `Nat.choose (2 * m) m` minimal
covers. -/
theorem minimalUnitWeightKnapsackCovers_card
    (m : ℕ) (hm : 0 < m) :
    {C : Finset (Fin (2 * m)) |
        IsMinimalKnapsackCover
          (unitWeightKnapsackWeights m)
          (unitWeightKnapsackCapacity m)
          C}.ncard =
      Nat.choose (2 * m) m := by
  have hCovers :
      {C : Finset (Fin (2 * m)) |
          IsMinimalKnapsackCover
            (unitWeightKnapsackWeights m)
            (unitWeightKnapsackCapacity m)
            C} =
        ((Finset.univ : Finset (Fin (2 * m))).powersetCard m :
          Set (Finset (Fin (2 * m)))) := by
    ext C
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and,
      minimalUnitWeightKnapsackCover_iff_card m hm]
  rw [hCovers, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

end UnitWeightKnapsack

end
