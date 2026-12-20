/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Conditionally complete ordered fields

The real numbers give an ordered field in which every nonempty bounded-above
set has a least upper bound and the rational cast is injective. In any
conditionally complete linearly ordered field, the reciprocals of the
positive integers have infimum zero.
-/

open scoped ConditionallyCompleteLinearOrderedField

/-- There is an ordered field in which every nonempty bounded-above set has a least upper
bound and the canonical map from the rationals is injective. The real numbers realize
these properties. -/
public theorem Real.exists_completeOrderedField :
    ∃ (R : Type) (hF : Field R) (hL : LinearOrder R) (hS : IsStrictOrderedRing R), by
      let _ : Field R := hF
      let _ : LinearOrder R := hL
      let _ : IsStrictOrderedRing R := hS
      exact
        (∀ {E : Set R}, E.Nonempty → BddAbove E → ∃ supE, IsLUB E supE) ∧
          Function.Injective (fun q : ℚ => (q : R)) := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, ?_⟩
  constructor
  · intro E hE hEb
    exact ⟨sSup E, isLUB_csSup hE hEb⟩
  · exact Rat.cast_injective

/-- In a conditionally complete linearly ordered field, the infimum of the reciprocals
of the positive natural numbers is zero. -/
public theorem sInf_range_one_div_nat_succ {α : Type*}
    [Field α] [ConditionallyCompleteLinearOrder α] [IsStrictOrderedRing α] :
    sInf (Set.range fun n : ℕ => (1 : α) / (n.succ : α)) = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.range_nonempty _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨n, rfl⟩, by simpa only [Nat.cast_succ] using hn⟩
