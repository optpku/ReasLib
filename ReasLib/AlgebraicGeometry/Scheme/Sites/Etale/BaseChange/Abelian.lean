/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactPrecomposition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback

/-!
# Underived base change for abelian étale sheaves

Inverse image on abelian sheaves over small étale sites is compatible with composition.
In a cartesian square with vertical maps `f` and `f'` and horizontal maps `g` and `g'`,
this identifies the inverse images obtained by the two paths around the square.
Taking the mate under the inverse-image and direct-image adjunctions gives
`underivedBaseChange`, the natural transformation from `g⁎ f₊` to `f'₊ g'⁎`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/-- Inverse image of an abelian small-étale sheaf along a morphism of schemes. -/
abbrev abelianPullbackAlong {A B : Scheme.{u}} (morphism : A ⟶ B)
    (sheaf : Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleAbelianSheafPullback morphism).obj sheaf

/-- The continuous direct-image functor for abelian sheaves on small étale sites. -/
abbrev abelianPushforwardAlong {A B : Scheme.{u}} (morphism : A ⟶ B) :
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf B.smallEtaleTopology AddCommGrpCat.{u} :=
  (smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
    B.smallEtaleTopology A.smallEtaleTopology

/-- Inverse image of abelian small-étale sheaves along a composite is the composite
of the inverse-image functors. -/
def etaleAbelianSheafPullback_comp {A B C : Scheme.{u}}
    (first : B ⟶ A) (second : C ⟶ B) :
    etaleAbelianSheafPullback first ⋙ etaleAbelianSheafPullback second ≅
      etaleAbelianSheafPullback (second ≫ first) :=
  let siteIso : smallEtalePullback first ⋙ smallEtalePullback second ≅
      smallEtalePullback (second ≫ first) := by
    let etaleBaseChangeAlong {U V : Scheme.{u}} (f : U ⟶ V) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun pb hp ↦
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
    let etaleHasPullbacksAlong {U V : Scheme.{u}} (f : U ⟶ V) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun {_} g _ ↦ (inferInstance : HasPullback g f)⟩
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) C B A second first
      (etaleBaseChangeAlong second) (etaleBaseChangeAlong first)
      (etaleHasPullbacksAlong second) (etaleHasPullbacksAlong first)
      (by infer_instance) (by infer_instance) (second ≫ first) rfl
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (second ≫ first)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology C.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso AddCommGrpCat.{u}
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

/-- A cartesian square of schemes induces the corresponding square of étale
inverse-image functors. -/
def etaleAbelianSheafPullback_square
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) :
    etaleAbelianSheafPullback g ⋙ etaleAbelianSheafPullback f' ≅
      etaleAbelianSheafPullback f ⋙ etaleAbelianSheafPullback g' :=
  etaleAbelianSheafPullback_comp g f' ≪≫
    eqToIso (congrArg (fun morphism : X' ⟶ Y ↦ etaleAbelianSheafPullback morphism)
      h_cart.w.symm) ≪≫
    (etaleAbelianSheafPullback_comp f g').symm

/-- The underived base-change mate from inverse image of direct image to
direct image of inverse image. -/
def underivedBaseChange
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) :
    abelianPushforwardAlong f ⋙ etaleAbelianSheafPullback g ⟶
      etaleAbelianSheafPullback g' ⋙ abelianPushforwardAlong f' :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleAbelianSheafPullback_square f g f' g' h_cart)

end AlgebraicGeometry.Scheme.Hom

end
