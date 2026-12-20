/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.FundamentalGroup.VanKampen
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Presentations of fundamental groups from open covers

Let a space be covered by two open sets with a common basepoint. If the first set and
the overlap are path connected and the second set is simply connected, van Kampen
identifies the fundamental group of the space with the fundamental group of the first
set modulo the normal closure of the image of the overlap.

`FundamentalGroup.equivPresentedGroupOfOpenCover` turns this quotient into a group
presentation when the fundamental group of the first set is identified with a free
group and the chosen relators generate the transported normal subgroup.
The accompanying lemma sends a loop class from the first set to the class of its
corresponding free word.
-/

public section

universe u v

open TopologicalSpace.Opens

namespace FundamentalGroup

variable {X : Type u} [TopologicalSpace X] {A : Type v}
variable (U V : TopologicalSpace.Opens (TopCat.of X)) (hcover : U ⊔ V = ⊤)
variable (x : X) (hxU : x ∈ U) (hxV : x ∈ V)
variable [PathConnectedSpace ↥U] [PathConnectedSpace ↥(U ⊓ V)] [SimplyConnectedSpace V]
variable (eU : FundamentalGroup ↥U ⟨x, hxU⟩ ≃* FreeGroup A) (R : Set (FreeGroup A))
variable
  (hR : Subgroup.normalClosure
      (Set.range (eU.toMonoidHom.comp (fundamental_group_inf_to_left U V x hxU hxV))) =
    Subgroup.normalClosure R)

/-- For an open cover by `U` and `V` with common basepoint `x`, suppose `U` and `U ∩ V`
are path connected and `V` is simply connected. An identification `eU` of `π₁(U,x)` with
the free group on `A` induces a presentation of `π₁(X,x)` with relators `R` when the
transported image of the left overlap map and `R` have the same normal closure. -/
noncomputable def equivPresentedGroupOfOpenCover :
    FundamentalGroup X x ≃* PresentedGroup R :=
  let π : FundamentalGroup ↥U ⟨x, hxU⟩ →* FundamentalGroup X x :=
    FundamentalGroup.map (inclusion' U).hom ⟨x, hxU⟩
  let ι := fundamental_group_inf_to_left U V x hxU hxV
  let hπ : Function.Surjective π :=
    fundamental_group_left_to_union_surjective U V hcover x hxU hxV
  let hker : π.ker = Subgroup.normalClosure (Set.range ι) :=
    fundamental_group_left_to_union_ker_eq_normal_closure_range U V hcover x hxU hxV
  let hmap : π.ker.map eU.toMonoidHom = Subgroup.normalClosure R := by
    rw [hker, Subgroup.map_normalClosure _ _ eU.surjective]
    exact (congrArg Subgroup.normalClosure (Set.range_comp eU.toMonoidHom ι).symm).trans hR
  (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.congr π.ker (Subgroup.normalClosure R) eU hmap)

/-- Under the presentation induced by the based open cover, the image in `π₁(X,x)` of
`g : π₁(U,x)` is sent to the class of the free word `eU g`. -/
theorem equivPresentedGroupOfOpenCover_apply_map (g : FundamentalGroup ↥U ⟨x, hxU⟩) :
    equivPresentedGroupOfOpenCover U V hcover x hxU hxV eU R hR
        (FundamentalGroup.map (inclusion' U).hom ⟨x, hxU⟩ g) =
      PresentedGroup.mk R (eU g) := by
  let π : FundamentalGroup ↥U ⟨x, hxU⟩ →* FundamentalGroup X x :=
    FundamentalGroup.map (inclusion' U).hom ⟨x, hxU⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective π
    (fundamental_group_left_to_union_surjective U V hcover x hxU hxV)
  have hmk : e (QuotientGroup.mk' π.ker g) = π g :=
    QuotientGroup.kerLift_mk π g
  have hsymm : e.symm (π g) = QuotientGroup.mk' π.ker g := by
    rw [← hmk, MulEquiv.symm_apply_apply]
  let ι := fundamental_group_inf_to_left U V x hxU hxV
  have hker : π.ker = Subgroup.normalClosure (Set.range ι) :=
    fundamental_group_left_to_union_ker_eq_normal_closure_range U V hcover x hxU hxV
  have hmap : π.ker.map eU.toMonoidHom = Subgroup.normalClosure R := by
    rw [hker, Subgroup.map_normalClosure _ _ eU.surjective]
    exact (congrArg Subgroup.normalClosure (Set.range_comp eU.toMonoidHom ι).symm).trans hR
  let q := QuotientGroup.congr π.ker (Subgroup.normalClosure R) eU hmap
  change q (e.symm (π g)) = PresentedGroup.mk R (eU g)
  exact (congrArg (fun z => q z) hsymm).trans
    (QuotientGroup.congr_mk' π.ker (Subgroup.normalClosure R) eU hmap g)

end FundamentalGroup
