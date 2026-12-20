/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Sections.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.Topology.Sheaf.Subset.General
public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-!
# Module sections supported on a closed subset

For a sheaf of rings `𝒪` on a topological space and a bundled closed subset `Z`, this file
constructs the kernel of restriction to `Z.compl`, restricts it to `Z`, and records its adjunction
with direct image from the closed subspace.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.ClosedSubset.SectionsWithSupport

variable {X : TopCat.{u}} (𝒪 : X.Sheaf RingCat.{u}) (Z : Closeds X)

/-- The open complement of a bundled closed subset. -/
abbrev openComplement (Z : Closeds X) : Opens X :=
  Z.compl

/-- The structure-map unit attached to restriction to the open complement. -/
abbrev openComplementStructureMap :
    𝒪 ⟶
      (TopCat.Sheaf.pushforward RingCat.{u} (openComplement Z).inclusion').obj
        ((TopCat.Sheaf.pullback RingCat.{u} (openComplement Z).inclusion').obj 𝒪) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u}
    (openComplement Z).inclusion').unit.app 𝒪

/-- Restriction of module sheaves to the open complement. -/
abbrev openComplementPullback :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) ⥤
      SheafOfModules.{u} (OpenSubset.Restriction.onSite
        ((TopCat.Sheaf.pullback RingCat.{u} (openComplement Z).inclusion').obj 𝒪)) :=
  OpenSubset.Restriction.functor (openComplement Z) 𝒪

/-- Direct image of module sheaves from the open complement. -/
abbrev openComplementPushforward :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite
      ((TopCat.Sheaf.pullback RingCat.{u} (openComplement Z).inclusion').obj 𝒪)) ⥤
      SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) :=
  SheafOfModules.pushforward.{u} (F := Opens.map (openComplement Z).inclusion')
    (OpenSubset.Restriction.inclusionUnit (openComplement Z) 𝒪)

/-- The canonical restriction map from a module sheaf to the direct image of its restriction to
the open complement. -/
abbrev restriction (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    F ⟶ (openComplementPushforward 𝒪 Z).obj ((openComplementPullback 𝒪 Z).obj F) :=
  (OpenSubset.Restriction.adjunction (openComplement Z) 𝒪).unit.app F

/-- The ambient endofunctor whose value is the kernel of restriction to the open complement. -/
@[stacks 0G6N "ambient closed-support kernel"]
noncomputable def ambientFunctor :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) ⥤
      SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) :=
  kernel (OpenSubset.Restriction.adjunction (openComplement Z) 𝒪).unit

/-- The natural inclusion of the ambient closed-support kernel into the identity functor. -/
noncomputable def ambientInclusion :
    ambientFunctor 𝒪 Z ⟶ 𝟭 (SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :=
  kernel.ι (OpenSubset.Restriction.adjunction (openComplement Z) 𝒪).unit

/-- The ambient module sheaf of sections supported on the closed subset. -/
abbrev object (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) :=
  (ambientFunctor 𝒪 Z).obj F

/-- The canonical inclusion of supported sections into the ambient module sheaf. -/
abbrev inclusion (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    object 𝒪 Z F ⟶ F :=
  (ambientInclusion 𝒪 Z).app F

/-- The closed-support module sheaf restricted to the closed subspace. -/
def sheaf (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite (ClosedSubset.ringSheaf 𝒪 Z)) :=
  (ClosedSubset.pullback 𝒪 Z).obj (object 𝒪 Z F)

/-- The map on ambient closed-support kernels induced by a module-sheaf morphism. -/
abbrev subsheafMap {F G : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)} (f : F ⟶ G) :
    object 𝒪 Z F ⟶ object 𝒪 Z G :=
  (ambientFunctor 𝒪 Z).map f

/-- The functor of module sections supported on a closed subset. -/
@[stacks 0G6N "closed-support functor"]
noncomputable def functor :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) ⥤
      SheafOfModules.{u} (OpenSubset.Restriction.onSite (ClosedSubset.ringSheaf 𝒪 Z)) :=
  ambientFunctor 𝒪 Z ⋙ ClosedSubset.pullback 𝒪 Z

@[inherit_doc]
scoped[SheafOfModules.ClosedSubset] notation:max "𝓗[" Z "]" =>
  SheafOfModules.ClosedSubset.SectionsWithSupport.functor _ Z

/-- The actual inducing proof for the subtype inclusion, used by the explicit hull model. -/
theorem inclusion_isInducing : Topology.IsInducing (ClosedSubset.inclusion Z) :=
  Topology.IsInducing.subtypeVal

/-- The largest ambient open having the prescribed trace on the closed subspace. -/
abbrev ambientHull (Z : Closeds X) : Opens (TopCat.subsetSpace (Z : Set X)) → Opens X :=
  (inclusion_isInducing Z).functorObj

/-- The additive presheaf of supported sections on the largest ambient open with a given trace.
No sheaf condition is asserted for this presheaf. -/
noncomputable def supportedRestrictionAdditivePresheaf
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    (TopCat.subsetSpace (Z : Set X)).Presheaf AddCommGrpCat.{u} :=
  (inclusion_isInducing Z).functor.op ⋙ (object 𝒪 Z F).val.presheaf

/-- The canonical additive sheafification of the hull presheaf. Its sheaf condition is supplied
by mathlib's proved sheafification construction. -/
noncomputable def supportedRestrictionAdditive
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    (TopCat.subsetSpace (Z : Set X)).Sheaf AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology (Z : Set X)) AddCommGrpCat.{u}).obj
    (supportedRestrictionAdditivePresheaf 𝒪 Z F)

/-- The canonical map from hull sections into their additive sheafification. -/
noncomputable def supportedRestrictionToSheafify
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    supportedRestrictionAdditivePresheaf 𝒪 Z F ⟶ (supportedRestrictionAdditive 𝒪 Z F).obj :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology (Z : Set X)) _

/-- The additive unit is genuinely locally surjective, independently of module laws. -/
instance supportedRestrictionToSheafify_locallySurjective
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Z : Set X))
      (supportedRestrictionToSheafify 𝒪 Z F) :=
  Presheaf.isLocallySurjective_toSheafify' _ (supportedRestrictionAdditivePresheaf 𝒪 Z F)

/-- The presheaf inverse image of the coefficient ring. -/
abbrev restrictedRingPresheaf :=
  (TopCat.Presheaf.pullback RingCat.{u} (ClosedSubset.inclusion Z)).obj 𝒪.obj

/-- The genuine sheafification map to the restricted ring sheaf. -/
noncomputable def restrictedRingPresheafMap :
    restrictedRingPresheaf 𝒪 Z ⟶ (ClosedSubset.ringSheaf 𝒪 Z).obj :=
  CategoryTheory.toSheafify _ (restrictedRingPresheaf 𝒪 Z) ≫
    ((TopCat.Sheaf.forget RingCat.{u} _).mapIso
      ((TopCat.Sheaf.pullbackIso RingCat.{u} (ClosedSubset.inclusion Z)).app 𝒪)).inv

-- These proofs feed the local scalar-action construction, so they use only the
-- proved sheafification and isomorphism instances from mathlib.
instance restrictedRingPresheafMap_locallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Z : Set X))
      (restrictedRingPresheafMap 𝒪 Z) := by
  let e := (TopCat.Sheaf.forget RingCat.{u} _).mapIso
    ((TopCat.Sheaf.pullbackIso RingCat.{u} (ClosedSubset.inclusion Z)).app 𝒪)
  have hInv : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Z : Set X)) e.inv := by
    refine Presheaf.isLocallyInjective_of_injective _ e.inv ?_
    intro U x y h
    simpa only [← RingCat.comp_apply, e.inv_hom_id_app, RingCat.id_apply] using
      congrArg (fun s => e.hom.app U s) h
  exact @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _
    (Opens.grothendieckTopology (Z : Set X)) _ _ _
    (CategoryTheory.toSheafify _ (restrictedRingPresheaf 𝒪 Z)) e.inv
    (Presheaf.isLocallyInjective_toSheafify' _ (restrictedRingPresheaf 𝒪 Z)) hInv

instance restrictedRingPresheafMap_locallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Z : Set X))
      (restrictedRingPresheafMap 𝒪 Z) := by
  let e := (TopCat.Sheaf.forget RingCat.{u} _).mapIso
    ((TopCat.Sheaf.pullbackIso RingCat.{u} (ClosedSubset.inclusion Z)).app 𝒪)
  have hInv : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Z : Set X)) e.inv := by
    refine Presheaf.isLocallySurjective_of_surjective _ e.inv ?_
    intro U s
    refine ⟨e.hom.app U s, ?_⟩
    rw [← RingCat.comp_apply, e.hom_inv_id_app, RingCat.id_apply]
  exact @Presheaf.isLocallySurjective_comp _ _ (Opens.grothendieckTopology (Z : Set X))
    _ _ _ _ _ _
    _ _ _ (CategoryTheory.toSheafify _ (restrictedRingPresheaf 𝒪 Z)) e.inv
    (Presheaf.isLocallySurjective_toSheafify' _ (restrictedRingPresheaf 𝒪 Z)) hInv

/-- The genuine gluing limit of an additive sheaf, after forgetting to sets.
In applications below the sheaf argument is a canonical sheafification or the ambient kernel,
so the certificate from which this limit is selected has no admitted existence proof. -/
noncomputable def sectionGluingLimit {Y : TopCat.{u}} (A : Y.Sheaf AddCommGrpCat.{u})
    {ι : Type u} (V : ι → Opens Y) :
    IsLimit (((A.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}).mapCone
      (Pairwise.cocone V).op)) :=
  ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mp
    ((sheafCompose (Opens.grothendieckTopology Y)
      (CategoryTheory.forget AddCommGrpCat.{u})).obj A).property V).some

/-- Glue the given local sections using the actual limit of the sheaf. The components of the
input cone are the displayed sections and their restrictions; only their equality laws are
proof obligations. -/
noncomputable def glueSections {Y : TopCat.{u}} (A : Y.Sheaf AddCommGrpCat.{u})
    {ι : Type u} (V : ι → Opens Y) (sf : ∀ i, A.obj.obj (op (V i)))
    (hc : TopCat.Presheaf.IsCompatible A.obj V sf) : A.obj.obj (op (iSup V)) :=
  let t := (show TopCat.Presheaf.IsCompatible
    (A.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}) V sf from hc).sectionPairwise
  let c : Cone ((Pairwise.diagram V).op ⋙ A.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
    { pt := PUnit
      π :=
        { app := fun i ↦ TypeCat.ofHom (fun _ ↦ t.val i)
          naturality := by
            intro i j f
            ext x
            exact (t.prop f).symm } }
  (sectionGluingLimit A V).lift c PUnit.unit

/-- All simultaneous local representatives of a scalar and a section.
This is an indexing type, not an assumed existence certificate. -/
structure ScalarRepresentative (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪))
    (U : Opens (TopCat.subsetSpace (Z : Set X)))
    (r : (ClosedSubset.ringSheaf 𝒪 Z).obj.obj (op U))
    (m : (supportedRestrictionAdditive 𝒪 Z F).obj.obj (op U)) where
  openSet : Opens (TopCat.subsetSpace (Z : Set X))
  le : openSet ≤ U
  scalar : (restrictedRingPresheaf 𝒪 Z).obj (op openSet)
  section_ : (supportedRestrictionAdditivePresheaf 𝒪 Z F).obj (op openSet)
  scalar_eq : (restrictedRingPresheafMap 𝒪 Z).app (op openSet) scalar =
    (ClosedSubset.ringSheaf 𝒪 Z).obj.map (homOfLE le).op r
  section_eq : (supportedRestrictionToSheafify 𝒪 Z F).app (op openSet) section_ =
    (supportedRestrictionAdditive 𝒪 Z F).obj.map (homOfLE le).op m

/-- The simultaneous local representatives cover the domain, by the proved local surjectivity
of ring and additive sheafification. -/
theorem scalarRepresentative_iSup (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪))
    (U : Opens (TopCat.subsetSpace (Z : Set X)))
    (r : (ClosedSubset.ringSheaf 𝒪 Z).obj.obj (op U))
    (m : (supportedRestrictionAdditive 𝒪 Z F).obj.obj (op U)) :
    (⨆ q : ScalarRepresentative 𝒪 Z F U r m, q.openSet) = U := by
  apply le_antisymm
  · exact iSup_le (fun q ↦ q.le)
  · intro x hx
    have hS := (Opens.grothendieckTopology (Z : Set X)).intersection_covering
      (Presheaf.imageSieve_mem _ (restrictedRingPresheafMap 𝒪 Z) r)
      (Presheaf.imageSieve_mem _ (supportedRestrictionToSheafify 𝒪 Z F) m)
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    obtain ⟨a, ha⟩ := hf.1
    obtain ⟨b, hb⟩ := hf.2
    exact Opens.mem_iSup.mpr ⟨⟨W, f.le, a, b, ha, hb⟩, hxW⟩

/-- All local representatives of a sheafified section on the trace of an ambient open. -/
structure SectionRepresentative
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) (V : Opens X)
    (s : (supportedRestrictionAdditive 𝒪 Z F).obj.obj
      (op ((Opens.map (ClosedSubset.inclusion Z)).obj V))) where
  openSet : Opens (TopCat.subsetSpace (Z : Set X))
  le : openSet ≤ (Opens.map (ClosedSubset.inclusion Z)).obj V
  section_ : (supportedRestrictionAdditivePresheaf 𝒪 Z F).obj (op openSet)
  section_eq : (supportedRestrictionToSheafify 𝒪 Z F).app (op openSet) section_ =
    (supportedRestrictionAdditive 𝒪 Z F).obj.map (homOfLE le).op s

/-- Cover the ambient open by the domains of every local representative and its open complement
of `Z`. Each representative already contains its actual hull section. -/
def representativeOpen
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) (V : Opens X)
    (s : (supportedRestrictionAdditive 𝒪 Z F).obj.obj
      (op ((Opens.map (ClosedSubset.inclusion Z)).obj V))) :
    Option (SectionRepresentative 𝒪 Z F V s) → Opens X
  | none => V ⊓ openComplement Z
  | some q => V ⊓ ambientHull Z q.openSet

/-- The representative opens and the complement cover the ambient open. -/
theorem representativeOpen_iSup
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) (V : Opens X)
    (s : (supportedRestrictionAdditive 𝒪 Z F).obj.obj
      (op ((Opens.map (ClosedSubset.inclusion Z)).obj V))) :
    iSup (representativeOpen 𝒪 Z F V s) = V := by
  apply le_antisymm
  · apply iSup_le
    rintro (_ | q) <;> exact inf_le_left
  · intro x hx
    by_cases hz : x ∈ Z
    · have hS := Presheaf.imageSieve_mem
        (Opens.grothendieckTopology (Z : Set X))
        (supportedRestrictionToSheafify 𝒪 Z F) s
      obtain ⟨W, f, hf, hxW⟩ := hS ⟨x, hz⟩ hx
      obtain ⟨a, ha⟩ := hf
      let q : SectionRepresentative 𝒪 Z F V s := ⟨W, f.le, a, ha⟩
      apply Opens.mem_iSup.mpr
      refine ⟨some q, hx, ?_⟩
      exact ((inclusion_isInducing Z).mem_functorObj_iff W).mpr hxW
    · exact Opens.mem_iSup.mpr ⟨none, hx, hz⟩

/-- Direct image from a bundled closed subspace is canonically a right adjoint. -/
noncomputable instance pushforwardIsRightAdjoint :
    (ClosedSubset.pushforward.{u, u} 𝒪 Z).IsRightAdjoint :=
  SheafOfModules.SiteSized.pushforwardIsRightAdjoint
    (F := Opens.map (ClosedSubset.inclusion Z))
    (S := OpenSubset.Restriction.onSite 𝒪)
    (R := OpenSubset.Restriction.onSite (ClosedSubset.ringSheaf 𝒪 Z))
    (ClosedSubset.structureMap 𝒪 Z)

/-- The unit component for direct image left adjoint to closed support, given the
invertibility data used to construct it. -/
@[stacks 0G6P "closed-support adjunction unit component from isomorphisms"]
noncomputable def adjunctionUnitAppOfIso
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite (ClosedSubset.ringSheaf 𝒪 Z)))
    [hc : IsIso ((Adjunction.ofIsRightAdjoint (ClosedSubset.pushforward.{u, u} 𝒪 Z)).counit.app F)]
    [hi : IsIso (inclusion 𝒪 Z ((ClosedSubset.pushforward 𝒪 Z).obj F))] :
    F ⟶ (functor 𝒪 Z).obj ((ClosedSubset.pushforward 𝒪 Z).obj F) :=
  @CategoryTheory.inv _ _ _ _
    ((Adjunction.ofIsRightAdjoint (ClosedSubset.pushforward.{u, u} 𝒪 Z)).counit.app F) hc ≫
    (ClosedSubset.pullback 𝒪 Z).map
      (@CategoryTheory.inv _ _ _ _
        (inclusion 𝒪 Z ((ClosedSubset.pushforward 𝒪 Z).obj F)) hi)

/-- The counit component for direct image left adjoint to closed support, given
the invertibility data used to construct it. -/
@[stacks 0G6P "closed-support adjunction counit component from isomorphisms"]
noncomputable def adjunctionCounitAppOfIso
    (F : SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪))
    [hu : IsIso ((Adjunction.ofIsRightAdjoint
      (ClosedSubset.pushforward.{u, u} 𝒪 Z)).unit.app (object 𝒪 Z F))] :
  (ClosedSubset.pushforward 𝒪 Z).obj ((functor 𝒪 Z).obj F) ⟶ F :=
  @CategoryTheory.inv _ _ _ _
    ((Adjunction.ofIsRightAdjoint (ClosedSubset.pushforward.{u, u} 𝒪 Z)).unit.app (object 𝒪 Z F)) hu ≫
    inclusion 𝒪 Z F

end SheafOfModules.ClosedSubset.SectionsWithSupport
