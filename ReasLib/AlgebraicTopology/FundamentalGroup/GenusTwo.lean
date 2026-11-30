module

public import ReasLib.AlgebraicTopology.FundamentalGroup.OneRelator
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Tactic.DeriveFintype

public section

universe u

open scoped commutatorElement

namespace GenusTwoSurface

/-- The four standard generators in the usual presentation of the genus-2 surface group. -/
inductive Generator
  | a1
  | b1
  | a2
  | b2
  deriving DecidableEq

/-- The four generators in constructor-index order. -/
protected abbrev Generator.enumList : List Generator := [.a1, .b1, .a2, .b2]

protected theorem Generator.enumList_getElem?_ctorIdx_eq (x : Generator) :
    Generator.enumList[Generator.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Generator.enumList_nodup : Generator.enumList.Nodup := by
  apply List.Nodup.of_map Generator.ctorIdx
  have h : Generator.enumList.map Generator.ctorIdx = List.range 4 := rfl
  exact h ▸ List.nodup_range

instance instFintypeGenerator : Fintype Generator where
  elems := ⟨(Generator.enumList : Multiset Generator),
    Multiset.coe_nodup.mpr Generator.enumList_nodup⟩
  complete x := by
    refine Finset.mem_def.mpr ?_
    change x ∈ (Generator.enumList : Multiset Generator)
    exact Multiset.mem_coe.mpr (List.mem_iff_getElem?.mpr
      ⟨Generator.ctorIdx x, Generator.enumList_getElem?_ctorIdx_eq x⟩)

/-- The standard relator `[a1,b1][a2,b2]` in the free group on the genus-2 generators. -/
abbrev relator : FreeGroup Generator :=
  let a1 := FreeGroup.of Generator.a1
  let b1 := FreeGroup.of Generator.b1
  let a2 := FreeGroup.of Generator.a2
  let b2 := FreeGroup.of Generator.b2
  ⁅a1, b1⁆ * ⁅a2, b2⁆

/-- The standard presentation of the genus-2 surface group. -/
abbrev Group :=
  PresentedGroup ({relator} : Set (FreeGroup Generator))

/-- The defining relator is trivial in the presented genus-2 surface group. -/
-- Proof sketch: `PresentedGroup.mk` kills every element of the chosen relation set, so the unique
-- relator `[a1,b1][a2,b2]` becomes the identity in the quotient group.
theorem relator_eq_one :
    PresentedGroup.mk ({relator} : Set (FreeGroup Generator))
      relator =
        (1 : Group) := by
  exact PresentedGroup.one_of_mem (by simp)

variable {X : Type u} [TopologicalSpace X]

variable (U V : TopologicalSpace.Opens (TopCat.of X)) (hcover : U ⊔ V = ⊤)
variable (x : X) (hxU : x ∈ U) (hxV : x ∈ V)
variable
  (pi1_U_equiv :
    FundamentalGroup ↥U ⟨x, hxU⟩ ≃* FreeGroup Generator)
  (pi1_inter_equiv :
    FundamentalGroup ↥(U ⊓ V) ⟨x, ⟨hxU, hxV⟩⟩ ≃* FreeGroup Unit)
variable [PathConnectedSpace ↥U] [PathConnectedSpace ↥(U ⊓ V)] [SimplyConnectedSpace V]
variable
  (attaching_map_eq :
    (pi1_U_equiv.toMonoidHom.comp (fundamental_group_inf_to_left U V x hxU hxV)).comp
        pi1_inter_equiv.symm.toMonoidHom =
      FreeGroup.lift fun _ : Unit ↦ relator)

/-- For a based open cover by `U` and `V`, with `U` and `U ∩ V` path connected and `V`
simply connected, the ambient fundamental group is equivalent to the standard genus-two
presentation when the given identifications send the overlap generator to
`[a1,b1][a2,b2]` via the inclusion into `U`. The equivalence identifies the quotient of
`π₁(U,x)` by the normal closure of the overlap image with the quotient of the free group
by the normal closure of this relator. -/
noncomputable def fundamentalGroupEquiv : FundamentalGroup X x ≃* Group :=
  FundamentalGroup.equivPresentedGroupOfOneRelator U V hcover x hxU hxV pi1_U_equiv
    pi1_inter_equiv relator attaching_map_eq

end GenusTwoSurface
