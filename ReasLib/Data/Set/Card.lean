/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Extended natural cardinalities of sets

This file supplies small proposition-level bridges around `Set.encard` that are useful when a
mathematical statement is phrased by existence and uniqueness rather than singleton equality.
It also ranks elements of a set by a weight with finite sublevels.
@stack 0C37
-/

@[expose] public section

universe u

namespace Set

variable {α : Type u}

/-- A set has extended cardinality one exactly when it has a unique element. -/
@[stacks 0C37 "extended cardinality one and unique membership"]
theorem encard_eq_one_iff_existsUnique_mem (s : Set α) :
    s.encard = 1 ↔ ∃! x, x ∈ s := by
  rw [encard_eq_one]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, mem_singleton x, fun y hy ↦ mem_singleton_iff.mp hy⟩
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    intro y hy
    exact mem_singleton_iff.mpr (hunique y hy)

/-- A weight with finite sublevels can be sorted, breaking ties arbitrarily.
The index starts at zero and each initial segment stays in its closed sublevel. -/
theorem exists_injective_nat_lt_ncard_sublevel {β : Type*} [LinearOrder β]
    (w : α → β) (hfin : ∀ i, {j | w j ≤ w i}.Finite) :
    ∃ φ : α → ℕ, Function.Injective φ ∧ (∀ i j, w i < w j → φ i < φ j) ∧
      ∀ i, φ i < {j | w j ≤ w i}.ncard := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let key (i : α) : β ×ₗ α := toLex (w i, i)
  let pred (i : α) := {j | key j < key i}
  have hsub (i : α) : pred i ⊂ {j | w j ≤ w i} := by
    refine ⟨fun j hj => Prod.Lex.monotone_fst (key j) (key i) (le_of_lt hj), ?_⟩
    exact fun h => lt_irrefl (key i) (h (show i ∈ {j | w j ≤ w i} from le_rfl))
  have hlt {i j : α} (h : key i < key j) : (pred i).ncard < (pred j).ncard := by
    apply Set.ncard_lt_ncard _ ((hfin j).subset (hsub j).1)
    exact ⟨fun _ hk => lt_trans hk h, fun he => lt_irrefl (key i) (he (show i ∈ pred j from h))⟩
  refine ⟨fun i => (pred i).ncard, ?_, fun i j hij => hlt (Prod.Lex.lt_iff.mpr (Or.inl hij)),
    fun i => Set.ncard_lt_ncard (hsub i) (hfin i)⟩
  intro i j he
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · exact (hlt h).ne he |>.elim
  · exact congrArg (fun z => (ofLex z).2) h
  · exact (hlt h).ne he.symm |>.elim

end Set
