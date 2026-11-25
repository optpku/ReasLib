module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

/-- The Weyl group of a subgroup is the quotient of its normalizer by the induced subgroup. -/
abbrev weylGroup (H : Subgroup G) : Type u :=
  Subgroup.normalizer H ⧸ H.subgroupOf (Subgroup.normalizer H)

/-- The Weyl group is definitionally the quotient of the normalizer by the induced subgroup. -/
theorem weylGroup_def (H : Subgroup G) :
    weylGroup H = (Subgroup.normalizer H ⧸ H.subgroupOf (Subgroup.normalizer H)) := by
  rfl

/-- For a normal subgroup `H`, its Weyl group is canonically the quotient `G ⧸ H`. -/
noncomputable def weylGroupMulEquivQuotientOfNormal (H : Subgroup G) [H.Normal] :
    weylGroup H ≃* G ⧸ H :=
  let h_normalizer : normalizer (H : Set G) = ⊤ :=
    H.normalizer_eq_top
  let e₁ :
      normalizer H ⧸ H.subgroupOf (normalizer H) ≃*
        (⊤ : Subgroup G) ⧸ H.subgroupOf (⊤ : Subgroup G) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq rfl h_normalizer
  let e₂ :
      (⊤ : Subgroup G) ⧸ H.subgroupOf (⊤ : Subgroup G) ≃* G ⧸ H :=
    QuotientGroup.congr
      (H.subgroupOf (⊤ : Subgroup G))
      H
      topEquiv
      (map_subgroupOf_eq_of_le le_top)
  e₁.trans e₂

end Subgroup

