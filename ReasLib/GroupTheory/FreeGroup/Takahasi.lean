module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Algebra.Order.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

universe u

public section

namespace Subgroup

variable {F : Type u} [Group F] [IsFreeGroup F]
variable (H : ℕ →o Subgroup F)

/-- In an ambient free group, an ascending chain of finitely generated subgroups
whose ranks are uniformly bounded is eventually constant. -/
theorem exists_stabilizing_index_of_bounded_rank (r : ℕ)
    (hfg : ∀ n, (H n).FG)
    (hrank :
      ∀ n,
        -- Local instance justification (proof-local temporary data): Group.rank requires the canonical finite-generation instance for this stage.
        letI : Group.FG (H n) :=
          (Group.fg_iff_subgroup_fg (H n)).2 (hfg n)
        Group.rank (H n) ≤ r) :
    ∃ N, ∀ n, N ≤ n → H n = H N := sorry

/-- If such a bounded-rank ascending chain stabilizes, its supremum equals a
stabilized stage. -/
theorem exists_iSup_eq_of_bounded_rank (r : ℕ)
    (hfg : ∀ n, (H n).FG)
    (hrank :
      ∀ n,
        -- Local instance justification (proof-local temporary data): Group.rank requires the canonical finite-generation instance for this stage.
        letI : Group.FG (H n) :=
          (Group.fg_iff_subgroup_fg (H n)).2 (hfg n)
        Group.rank (H n) ≤ r) :
    ∃ N, (⨆ n, H n) = H N := by
  have hstab : ∃ N, ∀ n, N ≤ n → H n = H N :=
    exists_stabilizing_index_of_bounded_rank H r hfg hrank
  rcases hstab with ⟨N, hN⟩
  refine ⟨N, le_antisymm ?_ (le_iSup H N)⟩
  refine iSup_le fun n ↦ ?_
  by_cases hn : n ≤ N
  · exact H.monotone hn
  · exact (hN n (Nat.le_of_not_ge hn)).le

end Subgroup

end
