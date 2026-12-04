module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.CompleteLattice.Basic

public section

/-- The infimum over dependent tuples is the iterated infimum over their prefixes and last
entries. -/
theorem Fin.iInf_snoc {n : ℕ} {α : Fin (n + 1) → Sort*} {β : Type*} [CompleteLattice β]
    (F : ((i : Fin (n + 1)) → α i) → β) :
    (⨅ x, F x) =
      ⨅ y : (i : Fin n) → α i.castSucc, ⨅ z : α (Fin.last n), F (Fin.snoc y z) := by
  apply le_antisymm
  · exact le_iInf fun y => le_iInf fun z => iInf_le F (Fin.snoc y z)
  · refine le_iInf fun x => ?_
    refine iInf_le_of_le (Fin.init x) ?_
    simpa only [Fin.snoc_init_self] using
      iInf_le (fun z => F (Fin.snoc (Fin.init x) z)) (x (Fin.last n))
