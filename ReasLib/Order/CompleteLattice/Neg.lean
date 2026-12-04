module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.CompleteLattice.Basic

public section

/-- Reindex an `iSup` by the involution `x ↦ -x`. -/
lemma iSup_comp_neg {α β : Type*} [AddGroup α] [CompleteLattice β] (g : α → β) :
    (iSup fun x => g (-x)) = iSup g := by
  have hneg : Function.Surjective (fun x : α => -x) := fun x => ⟨-x, neg_neg x⟩
  exact hneg.iSup_comp g
