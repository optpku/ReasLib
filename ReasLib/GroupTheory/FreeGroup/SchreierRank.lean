module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

universe u

public section

variable {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]

/-- A finite-index subgroup of a finite-rank free group has rank one less than
its index times the ambient group's rank one less. -/
theorem finiteIndex_subgroup_rank_sub_one_eq (H : Subgroup F) [H.FiniteIndex] :
    Group.rank H - 1 = H.index * (Group.rank F - 1) := sorry

end
