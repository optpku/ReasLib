/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/FreeAbelianGroup/Finsupp.lean
-/

module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! # Sums of generators of a free abelian group
-/

@[expose] public section

namespace FreeAbelianGroup

variable {X : Type*}

/-- The coefficient of `x` in the sum of the generators along a list `l` is the number of
occurrences of `x` in `l`. -/
theorem coeff_list_sum_map_of [BEq X] [LawfulBEq X] (x : X) (l : List X) :
    coeff x (l.map of).sum = l.count x := by
  classical
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.count_cons]
    simp [coeff, Finsupp.single_apply, add_comm]

/-- Two lists have the same sum of generators in `FreeAbelianGroup X` if and only if one is a
permutation of the other. -/
theorem list_sum_map_of_eq_list_sum_map_of_iff_perm {l l' : List X} :
    (l.map of).sum = (l'.map of).sum ↔ l.Perm l' := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.map _).sum_eq⟩
  classical
  refine List.perm_iff_count.2 fun x ↦ ?_
  have := congrArg (coeff x) h
  rwa [coeff_list_sum_map_of, coeff_list_sum_map_of, Nat.cast_inj] at this

end FreeAbelianGroup
