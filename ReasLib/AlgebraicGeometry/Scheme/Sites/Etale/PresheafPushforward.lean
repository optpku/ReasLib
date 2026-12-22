/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPullback

/-!
# Presheaf pushforward and sheafification along a scheme morphism

For `g : Y' ⟶ Y`, the abelian presheaf pushforward `g_*` is precomposition with
`smallEtalePullback g`. A downstairs map `α : G ⟶ g_* G'` factors uniquely through
sheafification as `α^# : G^# ⟶ g_* ((G')^#)`, and `α'` is the adjunct of `α^#`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Abelian presheaf pushforward along `g : Y' ⟶ Y` on small étale sites, sending `G'` to
the presheaf `V ↦ G'((smallEtalePullback g).obj V)`. -/
noncomputable abbrev presheafPushforwardAb {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    (Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (whiskeringLeft _ _ _).obj (smallEtalePullback g).op

/-- The unique sheaf map `α^# : G^# ⟶ g_* ((G')^#)` induced by a presheaf map
`α : G ⟶ g_* G'`, obtained by sheafifying through the unit of `G'`. -/
noncomputable def sheafifyPresheafPushforward {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G' : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : G ⟶ (presheafPushforwardAb g).obj G') :
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G ⟶
      (smallEtalePushforwardAb.{u, u} g).obj
        ((presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G') :=
  ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv G
      ((smallEtalePushforwardAb.{u, u} g).obj
        ((presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G'))).symm
    (α ≫ whiskerLeft (smallEtalePullback g).op (toSheafify Y'.smallEtaleTopology G'))

/-- The adjunct `α' : g⁻¹ G^# ⟶ (G')^#` of `α^#`. -/
noncomputable def sheafifyPresheafPushforwardAdjoint {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G' : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : G ⟶ (presheafPushforwardAb g).obj G') :
    ((smallEtalePullback g).sheafPullback AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).obj
        ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G) ⟶
      (presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G' :=
  let adj := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Y'.smallEtaleTopology
  (adj.homEquiv
      ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G)
      ((presheafToSheaf Y'.smallEtaleTopology AddCommGrpCat.{u}).obj G')).symm
    (sheafifyPresheafPushforward g α)

end AlgebraicGeometry.Scheme.Etale
