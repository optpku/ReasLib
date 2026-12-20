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
# One-relator presentations from open covers

Suppose `U` and `V` cover a space and contain a common basepoint. Assume `U` and
`U ∩ V` are path connected and `V` is simply connected. The Seifert–van Kampen
theorem identifies the ambient fundamental group with the quotient of the fundamental
group of `U` by the normal closure of the image of the fundamental group of `U ∩ V`.

If the fundamental group of `U` is identified with a free group and that of the
intersection is infinite cyclic, the inclusion sends the chosen generator of the
intersection to a word `r` in the free group. The quotient is then the group presented
by the single relator `r`. The equivalence sends the image of a loop from `U` to the
class of its corresponding word in the presented group.
-/

public section

universe u v

namespace FundamentalGroup

private theorem normalClosure_range_lift_unit {α : Type v} (r : FreeGroup α) :
    Subgroup.normalClosure (Set.range (FreeGroup.lift (fun _ : Unit ↦ r))) =
      Subgroup.normalClosure ({r} : Set (FreeGroup α)) := by
  rw [← MonoidHom.coe_range, FreeGroup.range_lift_eq_closure,
    Subgroup.normalClosure_closure_eq_normalClosure, Set.range_const]

variable {X : Type u} {α : Type v} [TopologicalSpace X]

variable (U V : TopologicalSpace.Opens (TopCat.of X)) (hcover : U ⊔ V = ⊤)
variable (x : X) (hxU : x ∈ U) (hxV : x ∈ V)
variable
  (pi1_U_equiv :
    FundamentalGroup ↥U ⟨x, hxU⟩ ≃* FreeGroup α)
  (pi1_inter_equiv :
    FundamentalGroup ↥(U ⊓ V) ⟨x, ⟨hxU, hxV⟩⟩ ≃* FreeGroup Unit)
variable [PathConnectedSpace ↥U] [PathConnectedSpace ↥(U ⊓ V)] [SimplyConnectedSpace V]
variable (r : FreeGroup α)
variable
  (attaching_map_eq :
    (pi1_U_equiv.toMonoidHom.comp (fundamental_group_inf_to_left U V x hxU hxV)).comp
        pi1_inter_equiv.symm.toMonoidHom =
      FreeGroup.lift fun _ : Unit ↦ r)

/-- Let the opens `U` and `V` cover `X` and contain the basepoint `x`. If `U` and `U ∩ V`
are path connected and `V` is simply connected, the ambient fundamental group is equivalent
to the free group on `α` modulo the normal closure of `r`, provided the given free-group
identifications send the overlap inclusion to the lift of the map taking the sole generator
of `FreeGroup Unit` to `r`. -/
noncomputable def equivPresentedGroupOfOneRelator :
    FundamentalGroup X x ≃* PresentedGroup ({r} : Set (FreeGroup α)) := by
  let φ := pi1_U_equiv.toMonoidHom
  let ψ := pi1_inter_equiv.symm.toMonoidHom
  let ι := fundamental_group_inf_to_left U V x hxU hxV
  let π : FundamentalGroup ↥U ⟨x, hxU⟩ →* FundamentalGroup X x :=
    FundamentalGroup.map (TopologicalSpace.Opens.inclusion' U).hom ⟨x, hxU⟩
  have hπ_surj : Function.Surjective π :=
    fundamental_group_left_to_union_surjective U V hcover x hxU hxV
  have hπ_ker : π.ker = Subgroup.normalClosure (Set.range ι) :=
    fundamental_group_left_to_union_ker_eq_normal_closure_range U V hcover x hxU hxV
  have hrange :
      Set.range (φ.comp ι) =
        Set.range (FreeGroup.lift fun _ : Unit ↦ r) := by
    calc
      Set.range (φ.comp ι) = Set.range ((φ.comp ι).comp ψ) := by
          ext y
          constructor
          · rintro ⟨z, rfl⟩
            exact ⟨pi1_inter_equiv z, by simp [φ, ψ]⟩
          · rintro ⟨z, rfl⟩
            exact ⟨pi1_inter_equiv.symm z, by simp [φ, ψ]⟩
      _ = Set.range (FreeGroup.lift fun _ : Unit ↦ r) := by
          simpa only [φ, ι, ψ] using
            congrArg
              (fun f : FreeGroup Unit →* FreeGroup α ↦ Set.range f)
              attaching_map_eq
  have hmap_ker :
      π.ker.map φ =
        Subgroup.normalClosure ({r} :
          Set (FreeGroup α)) := by
    calc
      π.ker.map φ = (Subgroup.normalClosure (Set.range ι)).map φ := by
            rw [hπ_ker]
      _ =
          Subgroup.normalClosure (φ '' Set.range ι) := by
            rw [Subgroup.map_normalClosure _ _ pi1_U_equiv.surjective]
      _ = Subgroup.normalClosure (Set.range (φ.comp ι)) := by
            congr 1
            ext y
            constructor
            · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
              exact ⟨w, rfl⟩
            · rintro ⟨w, rfl⟩
              exact ⟨_, ⟨w, rfl⟩, rfl⟩
      _ =
          Subgroup.normalClosure
            (Set.range (FreeGroup.lift fun _ : Unit ↦ r)) := by
            rw [hrange]
      _ =
          Subgroup.normalClosure ({r} :
            Set (FreeGroup α)) := by
            exact normalClosure_range_lift_unit r
  exact (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.trans
    (QuotientGroup.congr π.ker (Subgroup.normalClosure ({r} : Set (FreeGroup α)))
      pi1_U_equiv hmap_ker)

/-- The one-relator equivalence sends a loop included from `U` to the presented-group
class of its word under `pi1_U_equiv`. -/
theorem equivPresentedGroupOfOneRelator_apply_left (g : FundamentalGroup ↥U ⟨x, hxU⟩) :
    equivPresentedGroupOfOneRelator U V hcover x hxU hxV pi1_U_equiv pi1_inter_equiv
        r attaching_map_eq (FundamentalGroup.map (TopologicalSpace.Opens.inclusion' U).hom
          ⟨x, hxU⟩ g) =
      PresentedGroup.mk ({r} : Set (FreeGroup α)) (pi1_U_equiv g) := by
  let π : FundamentalGroup ↥U ⟨x, hxU⟩ →* FundamentalGroup X x :=
    FundamentalGroup.map (TopologicalSpace.Opens.inclusion' U).hom ⟨x, hxU⟩
  have hπ_surj : Function.Surjective π :=
    fundamental_group_left_to_union_surjective U V hcover x hxU hxV
  have hleft : (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm (π g) =
      QuotientGroup.mk' π.ker g :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm_apply_eq.mpr rfl
  change equivPresentedGroupOfOneRelator U V hcover x hxU hxV pi1_U_equiv pi1_inter_equiv
    r attaching_map_eq (π g) = _
  let first := (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm
  have htrans (second : (FundamentalGroup ↥U ⟨x, hxU⟩ ⧸ π.ker) ≃*
      (FreeGroup α ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup α)))) :
      first.trans second (π g) = second (first (π g)) :=
    MulEquiv.trans_apply first second (π g)
  simp only [equivPresentedGroupOfOneRelator]
  rewrite (config := { transparency := .default }) [htrans, hleft]
  exact rfl

end FundamentalGroup
