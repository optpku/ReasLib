/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

#check (AlgebraicGeometry.Scheme.Etale.presheafPushforwardAb :
    ∀ {Y Y' : Scheme.{u}} (g : Y' ⟶ Y),
    (Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}))

#check (AlgebraicGeometry.Scheme.Etale.sheafifyPresheafPushforward :
    ∀ {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G' : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : G ⟶ (presheafPushforwardAb g).obj G'),
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G ⟶
      (smallEtalePushforwardAb g).obj
        ((presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G'))

#check (AlgebraicGeometry.Scheme.Etale.sheafifyPresheafPushforwardAdjoint :
    ∀ {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G' : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : G ⟶ (presheafPushforwardAb g).obj G'),
    ((smallEtalePullback g).sheafPullback AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).obj
        ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G) ⟶
      (presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G')

/- Remark 63.4.9: the adjunct of the unique sheafification lift sends a germ over a
pointed étale neighborhood of the image geometric point to the germ of its image under
α over the pulled-back pointed neighborhood. -/

end
