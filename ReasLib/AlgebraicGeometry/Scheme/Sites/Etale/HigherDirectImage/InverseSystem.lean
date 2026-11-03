/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem
public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Higher direct images along affine-transition inverse systems
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (S : Scheme.{u})
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I,
    HasInjectiveResolutions
      (Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable (g : ∀ i : I, D.obj (OrderDual.toDual i) ⟶ S)
variable (hg : ∀ (i j : I) (hij : i ≤ j),
    OrderDualInverseSystem.transitionMap D hij ≫ g i = g j)
variable (c : Cone D)
variable (gX : c.pt ⟶ S)
variable (hgX : ∀ i : I, c.π.app (OrderDual.toDual i) ≫ g i = gX)
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [hSheafify_pt : HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [hAbelian_pt : Abelian (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [hInjectiveResolutions_pt :
    HasInjectiveResolutions (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable  (p : ℕ)

/-- The site isomorphism induced by the commuting triangle of structure maps. -/
def structureSiteCompIso {i j : I} (hij : i ≤ j) :
    smallEtalePullback (g i) ⋙
        smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ≅
      smallEtalePullback (g j) :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      (OrderDualInverseSystem.transitionMap D hij) (g i) (g j) (hg i j hij).symm).symm

/-- The underived pushforward composition isomorphism for a transition. -/
def structurePushforwardCompIso {i j : I} (hij : i ≤ j) :
    (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafPushforwardContinuous
          AddCommGrpCat.{u}
          (D.obj (OrderDual.toDual i)).smallEtaleTopology
          (D.obj (OrderDual.toDual j)).smallEtaleTopology ⋙
        (smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
          S.smallEtaleTopology (D.obj (OrderDual.toDual i)).smallEtaleTopology ≅
      (smallEtalePullback (g j)).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology :=
  schemePushforwardCompIso (structureSiteCompIso S D g hg hij)

include hg

include c gX hgX hSheafify_pt hAbelian_pt

/-- The site isomorphism induced by a cone projection and its structure map. -/
def coneSiteCompIso (i : I) :
    smallEtalePullback (g i) ⋙ smallEtalePullback (c.π.app (OrderDual.toDual i)) ≅
      smallEtalePullback gX :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      (c.π.app (OrderDual.toDual i)) (g i) gX (hgX i).symm).symm

/-- The underived pushforward composition isomorphism for a cone projection. -/
def conePushforwardCompIso (i : I) :
    (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
          AddCommGrpCat.{u}
          (D.obj (OrderDual.toDual i)).smallEtaleTopology
          c.pt.smallEtaleTopology ⋙
        (smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
          S.smallEtaleTopology (D.obj (OrderDual.toDual i)).smallEtaleTopology ≅
      (smallEtalePullback gX).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology c.pt.smallEtaleTopology :=
  schemePushforwardCompIso (coneSiteCompIso S D g c gX hgX i)

include c gX hgX

end AlgebraicGeometry.Scheme.Etale

end
