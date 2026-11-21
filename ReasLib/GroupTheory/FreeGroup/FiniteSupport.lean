module

public import Mathlib.Data.Finite.Defs
public import Mathlib.Algebra.Group.Defs
public import ReasLib.GroupTheory.FreeGroup.ElementaryNielsen

universe u v

public section

variable {F : Type u} [Group F] {X : Type v}

namespace FreeGroupBasis

/-- The set of indices whose chosen basis elements are moved by an automorphism. -/
def movedBasisSupport (basis : FreeGroupBasis X F) (α : MulAut F) : Set X :=
  {x | α (basis x) ≠ basis x}

private theorem finite_moved_one (basis : FreeGroupBasis X F) :
    (basis.movedBasisSupport (1 : MulAut F)).Finite := sorry

private theorem finite_moved_mul (basis : FreeGroupBasis X F) {α β : MulAut F}
    (hα : (basis.movedBasisSupport α).Finite)
    (hβ : (basis.movedBasisSupport β).Finite) :
    (basis.movedBasisSupport (α * β)).Finite := sorry

private theorem finite_moved_inv (basis : FreeGroupBasis X F) {α : MulAut F}
    (hα : (basis.movedBasisSupport α).Finite) :
    (basis.movedBasisSupport α⁻¹).Finite := sorry

/-- The subgroup of automorphisms that move only finitely many elements of a chosen basis. -/
def finiteMovedSubgroup (basis : FreeGroupBasis X F) : Subgroup (MulAut F) where
  carrier := {α | (basis.movedBasisSupport α).Finite}
  one_mem' := finite_moved_one basis
  mul_mem' := fun hα hβ ↦ finite_moved_mul basis hα hβ
  inv_mem' := fun hα ↦ finite_moved_inv basis hα

@[simp] theorem mem_finiteMovedSubgroup (basis : FreeGroupBasis X F) (α : MulAut F) :
    α ∈ basis.finiteMovedSubgroup ↔ (basis.movedBasisSupport α).Finite :=
  Iff.rfl

/-- The elementary Nielsen automorphism subgroup equals the subgroup with finite moved support. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_finiteMovedSubgroup
    (basis : FreeGroupBasis X F) :
    basis.elementaryNielsenAutomorphismSubgroup = basis.finiteMovedSubgroup := sorry

/-- Membership in the elementary Nielsen subgroup is equivalent to moving finitely many basis elements. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_iff
    (basis : FreeGroupBasis X F) (α : MulAut F) :
    α ∈ basis.elementaryNielsenAutomorphismSubgroup ↔ (basis.movedBasisSupport α).Finite := by
  rw [elementaryNielsenAutomorphismSubgroup_eq_finiteMovedSubgroup,
    FreeGroupBasis.mem_finiteMovedSubgroup]

end FreeGroupBasis
