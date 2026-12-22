/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselianSections

/-!
# Specialization maps on geometric stalks

A morphism from the strict henselization at `tbar` to the strict
henselization at `sbar`, over the base scheme, gives a map from the stalk
at `sbar` to the stalk at `tbar` of an étale sheaf of sets. The construction
uses supplied identifications of the stalks with global sections on the
strict henselizations and a supplied comparison for the iterated inverse
image. The map is obtained by pulling back sections and transporting
along those identifications.
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u v w

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- Transport sections pullback between supplied stalk-to-sections equivalences.
This operation depends on the supplied comparison and identifications. -/
noncomputable def étaleSpecializationMap
    (S : Scheme.{u}) (sbar tbar : Scheme.GeometricPoint S)
    (RshS RshT : Type u)
    [CommRing RshS] [Algebra (S.presheaf.stalk sbar.image) RshS]
    [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) RshS]
    [CommRing RshT] [Algebra (S.presheaf.stalk tbar.image) RshT]
    [IsStrictHenselizationOf (S.presheaf.stalk tbar.image) RshT]
    [HasWeakSheafify S.smallEtaleTopology (Type u)]
    [HasWeakSheafify (strictHenselizationScheme S sbar RshS).smallEtaleTopology (Type u)]
    [HasWeakSheafify (strictHenselizationScheme S tbar RshT).smallEtaleTopology (Type u)]
    (c : strictHenselizationScheme S tbar RshT ⟶
      strictHenselizationScheme S sbar RshS)
    [∀ P : S.Etaleᵒᵖ ⥤ Type u,
      (smallEtalePullback (strictHenselizationMap S sbar RshS)).op.HasLeftKanExtension P]
    [∀ P : S.Etaleᵒᵖ ⥤ Type u,
      (smallEtalePullback (strictHenselizationMap S tbar RshT)).op.HasLeftKanExtension P]
    [∀ P : (strictHenselizationScheme S sbar RshS).Etaleᵒᵖ ⥤ Type u,
      (smallEtalePullback c).op.HasLeftKanExtension P]
    (hc_over :
      c ≫ strictHenselizationMap S sbar RshS =
        strictHenselizationMap S tbar RshT)
    (F : Sheaf S.smallEtaleTopology (Type u))
    (eS :
      Scheme.Etale.stalk sbar F.obj ≃
        etaleGlobalSections
          (((smallEtalePullback (strictHenselizationMap S sbar RshS)).sheafPullback (Type u)
              S.smallEtaleTopology
              (strictHenselizationScheme S sbar RshS).smallEtaleTopology).obj F))
    (ePull :
      (((smallEtalePullback c).sheafPullback (Type u)
          (strictHenselizationScheme S sbar RshS).smallEtaleTopology
          (strictHenselizationScheme S tbar RshT).smallEtaleTopology).obj
          (((smallEtalePullback (strictHenselizationMap S sbar RshS)).sheafPullback (Type u)
              S.smallEtaleTopology
              (strictHenselizationScheme S sbar RshS).smallEtaleTopology).obj F)).obj.obj
        (op ((smallEtalePullback c).obj
          (MorphismProperty.Over.mk _
            (𝟙 (strictHenselizationScheme S sbar RshS)) inferInstance))) ≃
        etaleGlobalSections
          (((smallEtalePullback (strictHenselizationMap S tbar RshT)).sheafPullback (Type u)
              S.smallEtaleTopology
              (strictHenselizationScheme S tbar RshT).smallEtaleTopology).obj F))
    (eT :
      Scheme.Etale.stalk tbar F.obj ≃
        etaleGlobalSections
          (((smallEtalePullback (strictHenselizationMap S tbar RshT)).sheafPullback (Type u)
              S.smallEtaleTopology
              (strictHenselizationScheme S tbar RshT).smallEtaleTopology).obj F)) :
    Scheme.Etale.stalk sbar F.obj → Scheme.Etale.stalk tbar F.obj :=
  fun x ↦
    eT.symm
      (ePull
        ((fun _ ↦
            etaleSectionsPullback c
              (((smallEtalePullback (strictHenselizationMap S sbar RshS)).sheafPullback (Type u)
                  S.smallEtaleTopology
                  (strictHenselizationScheme S sbar RshS).smallEtaleTopology).obj F)
              (eS x))
          hc_over))

end AlgebraicGeometry.Scheme

end
