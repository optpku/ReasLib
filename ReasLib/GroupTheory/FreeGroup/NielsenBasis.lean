module

public import ReasLib.Algebra.Group.FreeGroup.ClosureBasis
public import ReasLib.GroupTheory.FreeGroup.NielsenBounds

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup

variable {X : Type u} [DecidableEq X]

/-- A Nielsen-reduced subset of a free group is a free basis of its generated subgroup. -/
theorem closure_preimage_isFreeGroupBasis_of_isNReduced
    (U : Set (FreeGroup X))
    (hU : IsNReduced U) :
    IsFreeGroupBasis {x : Subgroup.closure U | (x : FreeGroup X) ∈ U} := by
  rw [closure_preimage_isFreeGroupBasis_iff_no_trivial_reduced_word]
  intro w hw hred
  sorry

/-- For an N-reduced subset `U` of a free group, the canonical basis generators
and inverse generators lying in `Subgroup.closure U` are exactly those in
`U^{±1}`. The key argument writes an element of the closure as a reduced
product of letters from `U^{±1}` and applies the Nielsen length estimate. -/
theorem generator_symmetrization_inter_closure_eq
    (U : Set (FreeGroup X)) (hU : IsNReduced U) :
    ((Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} ∩
        (Subgroup.closure U : Set (FreeGroup X))) =
      ((Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} ∩ U^{±1}) := by
  sorry

/-- If an N-reduced subset `U` is a free basis of the ambient free group, then
its symmetrization equals that of the canonical basis. This follows by applying
the closure intersection result together with the canonical and closure free
basis characterizations. -/
theorem generator_symmetrization_eq_of_isFreeGroupBasis
    (U : Set (FreeGroup X)) (hU : IsNReduced U) (hBasis : IsFreeGroupBasis U) :
    (Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} = U^{±1} := by
  sorry

end FreeGroup
