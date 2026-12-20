/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Fin

/-!
# Covering demands by bounded subsets

Given natural demands on a finite index set, suppose each demand is at most
`k` and their sum is at most `k * r`. Then there are `k` subsets of size at
most `r` such that each index occurs in at least as many subsets as its demand.

The construction lists the copies of each index consecutively and assigns
the positions cyclically to the subsets.
-/

open scoped BigOperators

public section

namespace Finset

variable {n : ℕ}

/-- If each natural demand `a i` is at most `k` and the total demand is at most `k * r`,
there are `k` subsets of size at most `r` whose indicator vectors together cover the demand. -/
lemma exists_bounded_subsets_covering_demand
    {r k : ℕ}
    {a : Fin n → ℕ}
    (ha_bound : ∀ i : Fin n, a i ≤ k)
    (ha_sum : ∑ i : Fin n, a i ≤ k * r) :
    ∃ B : Fin k → Finset (Fin n),
      (∀ q, (B q).card ≤ r) ∧
      ∀ i : Fin n, a i ≤ ∑ q : Fin k, if i ∈ B q then 1 else 0 := by
  by_cases hk_zero : k = 0
  · subst k
    refine ⟨fun q ↦ Fin.elim0 q, ?_, ?_⟩
    · intro q
      exact Fin.elim0 q
    · intro i
      -- With no rows available, the coordinate bound forces every demand to vanish.
      simpa using ha_bound i
  · classical
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_zero
    let offset : Fin n → ℕ := fun i ↦ ∑ j ∈ Finset.Iio i, a j
    let position : (Σ i : Fin n, Fin (a i)) → ℕ :=
      fun z ↦ offset z.1 + z.2
    let slots : Fin k → Finset (Σ i : Fin n, Fin (a i)) :=
      fun q ↦ (Finset.univ.sigma fun i ↦ Finset.univ).filter
        (fun z ↦ position z % k = q)
    let B : Fin k → Finset (Fin n) := fun q ↦ (slots q).image Sigma.fst
    have prefix_add (i : Fin n) :
        offset i + a i = ∑ j ∈ Finset.Iic i, a j := by
      rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons]
      simp only [offset]
      omega
    have prefix_mono {i j : Fin n} (hij : i < j) :
        offset i + a i ≤ offset j := by
      rw [prefix_add]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro u hu
        exact Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hu) hij)
      · intro u huIio huIic
        exact Nat.zero_le (a u)
    have prefix_le_total (i : Fin n) :
        offset i + a i ≤ ∑ j : Fin n, a j := by
      rw [prefix_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦
        Nat.zero_le (a u)
    have position_lt_total (z : Σ i : Fin n, Fin (a i)) :
        position z < ∑ j : Fin n, a j := by
      exact lt_of_lt_of_le (by simp [position]) (prefix_le_total z.1)
    have position_injective : Function.Injective position := by
      rintro ⟨i, z⟩ ⟨j, w⟩ hposition
      rcases lt_trichotomy i j with hij | hij | hji
      · have hlt : position ⟨i, z⟩ < position ⟨j, w⟩ := by
          exact lt_of_lt_of_le (by simp [position])
            ((prefix_mono hij).trans (Nat.le_add_right (offset j) w))
        exact (hlt.ne hposition).elim
      · subst j
        have hzw : z = w := by
          apply Fin.ext
          simpa [position] using Nat.add_left_cancel hposition
        subst w
        rfl
      · have hlt : position ⟨j, w⟩ < position ⟨i, z⟩ := by
          exact lt_of_lt_of_le (by simp [position])
            ((prefix_mono hji).trans (Nat.le_add_right (offset i) z))
        exact (hlt.ne hposition.symm).elim
    refine ⟨B, ?_, ?_⟩
    · intro q
      calc
        (B q).card ≤ (slots q).card := by
          exact Finset.card_image_le
        _ ≤ (Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun z ↦ position z / k) ?_ ?_
          · intro z hz
            apply Finset.mem_range.mpr
            apply (Nat.div_lt_iff_lt_mul hk_pos).2
            have hposition := position_lt_total z
            exact lt_of_lt_of_le hposition (by simpa [Nat.mul_comm] using ha_sum)
          · intro x hx y hy hquotient
            apply position_injective
            have hxmod : position x % k = q := by
              exact (Finset.mem_filter.mp hx).2
            have hymod : position y % k = q := by
              exact (Finset.mem_filter.mp hy).2
            calc
              position x = position x % k + k * (position x / k) :=
                (Nat.mod_add_div (position x) k).symm
              _ = position y % k + k * (position y / k) := by
                rw [hxmod, hymod]
                exact congrArg (fun v ↦ (q : ℕ) + k * v) hquotient
              _ = position y := Nat.mod_add_div (position y) k
        _ = r := Finset.card_range r
    · intro i
      let residue : Fin (a i) → Fin k := fun z ↦
        ⟨(offset i + z) % k, Nat.mod_lt _ hk_pos⟩
      have residue_maps :
          Set.MapsTo residue (Finset.univ : Finset (Fin (a i)))
            ((Finset.univ : Finset (Fin k)).filter fun q ↦ i ∈ B q) := by
        intro z hz
        have hmem : i ∈ B (residue z) := by
          dsimp [B]
          rw [Finset.mem_image]
          refine ⟨⟨i, z⟩, ?_, rfl⟩
          simp [slots, position, residue]
        simpa using hmem
      have residue_injective : Set.InjOn residue (Finset.univ : Finset (Fin (a i))) := by
        intro z hz w hw hresidue
        have hmod : offset i + z ≡ offset i + w [MOD k] := by
          exact congrArg Fin.val hresidue
        have hzw_le : offset i + z ≤ offset i + w := by
          apply hmod.le_of_lt_add
          have hz_lt : (z : ℕ) < k := lt_of_lt_of_le z.isLt (ha_bound i)
          omega
        have hwz_le : offset i + w ≤ offset i + z := by
          apply hmod.symm.le_of_lt_add
          have hw_lt : (w : ℕ) < k := lt_of_lt_of_le w.isLt (ha_bound i)
          omega
        apply Fin.ext
        omega
      have hcard := Finset.card_le_card_of_injOn residue residue_maps residue_injective
      calc
        a i = (Finset.univ : Finset (Fin (a i))).card := by simp
        _ ≤ ((Finset.univ : Finset (Fin k)).filter fun q ↦ i ∈ B q).card := hcard
        _ = ∑ q : Fin k, if i ∈ B q then 1 else 0 := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
            (Finset.card_eq_sum_ite
              (Finset.filter_subset (fun q : Fin k ↦ i ∈ B q) Finset.univ))

end Finset
