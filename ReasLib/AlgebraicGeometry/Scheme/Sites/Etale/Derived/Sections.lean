/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Abelian
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.Derived
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right

/-!
# Global sections and germs on the small étale site

For sheaves of abelian groups, the constructions here use canonical
left-exact sheafification to form the global sections functor. They
identify global sections of a direct image with global sections on
the source. On the spectrum of an algebraically closed field, they
also give the germ map from global sections to the stalk at the
identity geometric point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

/- Private implementation visibility justification: public comparison maps use private
cochain and germ constructions without exporting an implementation interface. -/
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {X S : Scheme.{u}}

/-- Abelian-group presheaves on the small étale site have canonical left-exact sheafification. -/
private abbrev sectionsSheafification (T : Scheme.{u}) :
    HasSheafify T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (@instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
          T.Etale inferInstance T.smallEtaleTopology AddCommGrpCat.{u + 1} inferInstance
          (fun P U cover ↦ inferInstance) (fun U ↦ inferInstance)
          _ _ inferInstance inferInstance
          (fun U ↦ @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
            (CategoryTheory.forget AddCommGrpCat.{u + 1})
            AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
            (T.smallEtaleTopology.Cover U)ᵒᵖ inferInstance
            (@isFiltered_op_of_isCofiltered (T.smallEtaleTopology.Cover U) inferInstance
              (isCofiltered_of_semilatticeInf_nonempty (T.smallEtaleTopology.Cover U)))) inferInstance
          (fun {U} cover ↦ inferInstance) inferInstance inferInstance (fun U ↦ inferInstance))

/-- Abelian étale sheaves form an abelian category via left-exact sheafification. -/
private abbrev sectionsAbelian (T : Scheme.{u}) :
    CategoryTheory.Abelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  @sheafIsAbelian _ _ _ _ inferInstance _ (sectionsSheafification T)

/-- Global étale sections with the canonical sheafification evidence fixed. -/
private abbrev globalSectionsFunctor (T : Scheme.{u}) :=
  @siteAbelianSectionsFunctor.{u + 1, u, u + 1} T.Etale inferInstance
    T.smallEtaleTopology (globalEtale T) (sectionsSheafification T)

/-- Global sections of a direct image identify with global sections on its domain. -/
private def directImageSectionsUnderivedIso (f : X ⟶ S) :
    Abelian.directImage f ⋙
        globalSectionsFunctor S ≅
      globalSectionsFunctor X :=
  @SiteAbelianSectionsDerived.sectionsIso _ _ _ _ _ _ (smallEtalePullback f)
      inferInstance (sectionsSheafification S) (sectionsSheafification X) (globalEtale S) ≪≫
    (sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso
      (globalEtalePullbackIso f).symm.op

/-- The geometric point of its own spectrum with identity structure morphism. -/
private def identityGeometricPoint (s : GeometricPoint S) :
    GeometricPoint (Spec (.of s.K)) :=
  @GeometricPoint.of _ s.K inferInstance s.isAlgClosed (𝟙 _)

/-- Sections on the spectrum of a geometric field map to the identity-point stalk by germs. -/
private def identityPointGerm (s : GeometricPoint S) :
    globalSectionsFunctor (Spec (.of s.K)) ⟶
      (etaleStalkExact (identityGeometricPoint s)).obj :=
  (sheafSectionsNatIsoEvaluation
    (J := (Spec (.of s.K)).smallEtaleTopology) (A := AddCommGrpCat.{u + 1})
    (X := globalEtale (Spec (.of s.K)))).hom ≫
    whiskerLeft (sheafToPresheaf _ AddCommGrpCat.{u + 1})
      ((identityGeometricPoint s).toSmallEtalePoint.toPresheafFiberNatTrans
        (globalEtale (Spec (.of s.K))) (Over.homMk (𝟙 _) (Category.comp_id _)))

end AlgebraicGeometry.Scheme.Etale.Derived

end
