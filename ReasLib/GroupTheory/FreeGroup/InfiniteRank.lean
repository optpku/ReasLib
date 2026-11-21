module
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

universe u

public section

variable {F : Type u} [Group F]
variable [IsFreeGroup F]

/-- A free group with more than one chosen generator has a subgroup that is not finitely generated. -/
theorem exists_non_fg_subgroup_of_rank_gt_one
    (hRank : Nontrivial (IsFreeGroup.Generators F)) : ∃ H : Subgroup F, ¬ H.FG := by
  let _ : Nontrivial (IsFreeGroup.Generators F) := hRank
  sorry

/-- A free group with more than one chosen generator has a subgroup admitting a free basis indexed by an infinite type. -/
theorem exists_subgroup_with_infinite_free_basis_of_rank_gt_one
    (hRank : Nontrivial (IsFreeGroup.Generators F)) :
    ∃ (H : Subgroup F) (ι : Type u), Infinite ι ∧ Nonempty (FreeGroupBasis ι H) := by
  let _ : Nontrivial (IsFreeGroup.Generators F) := hRank
  sorry
