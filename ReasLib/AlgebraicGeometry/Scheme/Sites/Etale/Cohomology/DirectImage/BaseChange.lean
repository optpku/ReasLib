/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Abelian.Injective.Resolution.ExactMap
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Étale inverse images for higher direct image base change

The inverse image functor on abelian sheaves on the small étale site
preserves finite colimits by its adjunction with direct image. The natural
isomorphism `inverseImageCompIso` identifies successive inverse images with
the inverse image along the composite morphism of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace HigherDirectImage

variable [∀ {S X : Scheme.{u}} (morphism : X ⟶ S),
    ((smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]

/-- Inverse image of abelian étale sheaves preserves finite colimits by its adjunction. -/
instance inverseImage_preservesFiniteColimits {S X : Scheme.{u}} (morphism : X ⟶ S) :
    PreservesFiniteColimits ((smallEtalePullback morphism).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology) where
  preservesFiniteColimits := fun _ _ _ =>
    ((smallEtalePullback morphism).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology).leftAdjoint_preservesColimits
        |>.preservesColimitsOfShape

/-- Successive inverse images of abelian étale sheaves identify with inverse image
along the composite scheme morphism. -/
def inverseImageCompIso {S X Y : Scheme.{u}} (first : Y ⟶ X) (second : X ⟶ S) :
    (smallEtalePullback second).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback first).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology Y.smallEtaleTopology ≅
    (smallEtalePullback (first ≫ second)).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology :=
  let siteIso : smallEtalePullback second ⋙ smallEtalePullback first ≅
      smallEtalePullback (first ≫ second) := by
    let stableAlong {A B : Scheme.{u}} (f : A ⟶ B) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun pb hp =>
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
    let pullbacksAlong {A B : Scheme.{u}} (f : A ⟶ B) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun {_} g _ => (inferInstance : HasPullback g f)⟩
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) Y X S first second
      (stableAlong first) (stableAlong second) (pullbacksAlong first) (pullbacksAlong second)
      (by infer_instance) (by infer_instance) (first ≫ second) rfl
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Y.smallEtaleTopology)
    ((smallEtalePullback (first ≫ second)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp'
      siteIso
      AddCommGrpCat.{u} S.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology)

end HigherDirectImage

end AlgebraicGeometry.Scheme.Etale
