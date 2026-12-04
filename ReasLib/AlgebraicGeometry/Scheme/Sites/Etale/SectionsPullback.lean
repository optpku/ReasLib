/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Pullback of global sections of étale sheaves

Global sections on the small étale site are obtained by evaluating a sheaf
at the identity object. For a morphism `f : X ⟶ Y`, evaluating the unit of
the inverse-image and direct-image adjunction at the identity of `Y` gives
a map from global sections on `Y` to sections of the inverse image at the
base change of that object to `X`. The construction is given for sheaves of
sets and of abelian groups.
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u v

@[expose] public section

noncomputable section

attribute [local instance] HasSheafify.isRightAdjoint

namespace AlgebraicGeometry.Scheme

/-- Global sections of an étale sheaf of sets at the identity étale object. -/
abbrev etaleGlobalSections {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (Type v)) : Type v :=
  F.obj.obj (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance))

/-- Sections of an inverse-image étale sheaf at the base change of the identity object. -/
abbrev etalePullbackIdentitySections {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type v)) : Type v :=
  ((Sheaf.smallEtaleInverseImage f (Type v)).obj G).obj.obj
    (op ((smallEtalePullback f).obj (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)))

/-- Pullback of global sections of an étale sheaf of sets along a scheme morphism,
valued at the base change of the identity étale object. -/
def etaleSectionsPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [HasWeakSheafify Y.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type v)) :
    etaleGlobalSections G →
      (((smallEtalePullback f).sheafPullback (Type v)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).obj.obj
        (op ((smallEtalePullback f).obj
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) :=
  fun s ↦
    ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso (Type v)
        (((smallEtalePullback f).sheafPullback (Type v)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G)
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom
      ((((smallEtalePullback f).sheafAdjunctionContinuous
            (Type v) Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
        (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) s)

/-- Pullback of abelian global sections along a scheme morphism, as the adjunction-unit
component at the identity étale object. -/
def etaleAbelianSectionsPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ((sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G).obj
        (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) ⟶
      (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).obj.obj
        (op ((smallEtalePullback f).obj
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) :=
  ((((smallEtalePullback f).sheafAdjunctionContinuous
          AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
      (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) ≫
    ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso AddCommGrpCat.{u}
        (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).obj G)
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom

end AlgebraicGeometry.Scheme

end
