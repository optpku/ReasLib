/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Reindexing a supremum by negation

Negation is a surjection on an additive group because it is an involution. Thus
indexing a family by the negatives of all group elements leaves its supremum unchanged
in any complete lattice.
-/

public section

/-- Reindex an `iSup` by the involution `x ↦ -x`. -/
lemma iSup_comp_neg {α β : Type*} [AddGroup α] [CompleteLattice β] (g : α → β) :
    (iSup fun x => g (-x)) = iSup g := by
  have hneg : Function.Surjective (fun x : α => -x) := fun x => ⟨-x, neg_neg x⟩
  exact hneg.iSup_comp g
