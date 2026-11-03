/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Injective

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

#check (AlgebraicGeometry.Scheme.Hom.abelianPullbackAlong :
  ∀ {A B : Scheme.{u}} (morphism : A ⟶ B),
    Sheaf B.smallEtaleTopology AddCommGrpCat.{u} →
      Sheaf A.smallEtaleTopology AddCommGrpCat.{u})

#check (AlgebraicGeometry.Scheme.Hom.abelianPushforwardAlong :
  ∀ {A B : Scheme.{u}} (morphism : A ⟶ B),
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf B.smallEtaleTopology AddCommGrpCat.{u})

#check (AlgebraicGeometry.Scheme.Hom.etaleAbelianSheafPullback_comp :
  ∀ {A B C : Scheme.{u}} (first : B ⟶ A) (second : C ⟶ B),
    etaleAbelianSheafPullback first ⋙ etaleAbelianSheafPullback second ≅
      etaleAbelianSheafPullback (second ≫ first))

#check (AlgebraicGeometry.Scheme.Hom.etaleAbelianSheafPullback_square :
  ∀ (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X),
    IsPullback g' f' f g →
      (etaleAbelianSheafPullback g ⋙ etaleAbelianSheafPullback f' ≅
        etaleAbelianSheafPullback f ⋙ etaleAbelianSheafPullback g'))

#check (AlgebraicGeometry.Scheme.Hom.underivedBaseChange :
  ∀ (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X),
    IsPullback g' f' f g →
      (abelianPushforwardAlong f ⋙ etaleAbelianSheafPullback g ⟶
        etaleAbelianSheafPullback g' ⋙ abelianPushforwardAlong f'))

end AlgebraicGeometry.Scheme.Hom

end
