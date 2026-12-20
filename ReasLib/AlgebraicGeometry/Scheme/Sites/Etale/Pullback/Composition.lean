/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Composition of inverse images on the small étale site

For composable morphisms `X ⟶ Y ⟶ Z`, inverse image along the composite
is naturally isomorphic to inverse image from `Z` to `Y` followed by
inverse image from `Y` to `X`. Under the weak sheafification and left Kan
extension assumptions, this isomorphism is obtained by passing from the
composition isomorphism of direct images to their left adjoints.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The inverse-image comparison for a composite of morphisms of schemes. -/
noncomputable def smallEtaleSheafPullbackCompIso
    {A : Type v} [Category.{w} A]
    [HasWeakSheafify X.smallEtaleTopology A]
    [HasWeakSheafify Y.smallEtaleTopology A]
    [HasWeakSheafify Z.smallEtaleTopology A]
    [∀ P : Y.Etaleᵒᵖ ⥤ A, (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : Z.Etaleᵒᵖ ⥤ A, (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Z.Etaleᵒᵖ ⥤ A, (smallEtalePullback (f ≫ g)).op.HasLeftKanExtension P] :
    (smallEtalePullback (f ≫ g)).sheafPullback A Z.smallEtaleTopology X.smallEtaleTopology ≅
      (smallEtalePullback g).sheafPullback A Z.smallEtaleTopology Y.smallEtaleTopology ⋙
        (smallEtalePullback f).sheafPullback A Y.smallEtaleTopology X.smallEtaleTopology := by
  exact (Adjunction.leftAdjointCompIso
    (smallEtalePullback_sheafAdjunction g A)
    (smallEtalePullback_sheafAdjunction f A)
    (smallEtalePullback_sheafAdjunction (f ≫ g) A)
    (let siteIso :
        smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g) := by
       let stableAlong {S T : Scheme.{u}} (h : S ⟶ T) :
           MorphismProperty.IsStableUnderBaseChangeAlong
             (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h :=
         ⟨fun pb hp =>
           AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
       let pullbacksAlong {S T : Scheme.{u}} (h : S ⟶ T) :
           MorphismProperty.HasPullbacksAlong
             (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h :=
         ⟨fun {_} k _ => (inferInstance : CategoryTheory.Limits.HasPullback k h)⟩
       refine Iso.symm ?_
       exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
         (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) X Y Z f g
         (stableAlong f) (stableAlong g) (pullbacksAlong f) (pullbacksAlong g)
         (by infer_instance) (by infer_instance) (f ≫ g) rfl
     Functor.sheafPushforwardContinuousComp' siteIso A Z.smallEtaleTopology
       Y.smallEtaleTopology X.smallEtaleTopology)).symm

end AlgebraicGeometry.Scheme
