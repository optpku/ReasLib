/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem

/-!
# Étale direct image in inverse systems

A compatible family of morphisms between two inverse systems of schemes gives
commutative squares at each transition. This module uses those squares to compare
the two composites of pullback on the small étale sites and to identify the
corresponding composites of direct image on abelian sheaves.

For a cone over the base system, `baseConePullbackMap` uses the counit of the
transition adjunction to compare pulling a transition direct image to the cone
point with pulling the sheaf back along the later projection.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (DX DS : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I,
    HasInjectiveResolutions
      (Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ i : I, HasSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable (g : ∀ i : I, DX.obj (OrderDual.toDual i) ⟶ DS.obj (OrderDual.toDual i))
variable (hg : ∀ {i j : I} (hij : i ≤ j),
    OrderDualInverseSystem.transitionMap DX hij ≫ g i =
      g j ≫ OrderDualInverseSystem.transitionMap DS hij)
variable (cX : Cone DX) (cS : Cone DS)
variable (gX : cX.pt ⟶ cS.pt)
variable (hgX : ∀ i : I,
    cX.π.app (OrderDual.toDual i) ≫ g i = gX ≫ cS.π.app (OrderDual.toDual i))
variable [HasSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasInjectiveResolutions (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable  (p : ℕ)

namespace HigherDirectImage.InverseSystem

private def sitePullbackCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (k : Y ⟶ Z)
    (fk : X ⟶ Z) (hfk : fk = f ≫ k) :
    smallEtalePullback k ⋙ smallEtalePullback f ≅ smallEtalePullback fk := by
  let etaleBaseChangeAlong {A B : Scheme.{u}} (a : A ⟶ B) :
      MorphismProperty.IsStableUnderBaseChangeAlong
        (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) a :=
    ⟨fun pb hp =>
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
  let etalePullbacksAlong {A B : Scheme.{u}} (a : A ⟶ B) :
      MorphismProperty.HasPullbacksAlong
        (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) a :=
    ⟨fun {_} b _ => (inferInstance : HasPullback b a)⟩
  refine Iso.symm ?_
  exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
    (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) X Y Z f k
    (etaleBaseChangeAlong f) (etaleBaseChangeAlong k)
    (etalePullbacksAlong f) (etalePullbacksAlong k)
    (by infer_instance) (by infer_instance) fk hfk

/-- Transition compatibility identifies the source-side composite of small étale
pullbacks with pullback along the base-side composite scheme morphism. -/
@[no_expose] def structureSiteCompIso {i j : I} (hij : i ≤ j) :
    smallEtalePullback (g i) ⋙
        smallEtalePullback (OrderDualInverseSystem.transitionMap DX hij) ≅
      smallEtalePullback (g j ≫ OrderDualInverseSystem.transitionMap DS hij) :=
  sitePullbackCompIso (OrderDualInverseSystem.transitionMap DX hij) (g i)
    (g j ≫ OrderDualInverseSystem.transitionMap DS hij) (hg hij).symm

/-- The base-side composite of small étale pullbacks identifies with pullback
along the composite scheme morphism. -/
@[no_expose] def structureSiteCompIso_base {i j : I} (hij : i ≤ j) :
    smallEtalePullback (OrderDualInverseSystem.transitionMap DS hij) ⋙
        smallEtalePullback (g j) ≅
      smallEtalePullback (g j ≫ OrderDualInverseSystem.transitionMap DS hij) :=
  sitePullbackCompIso (g j) (OrderDualInverseSystem.transitionMap DS hij)
    (g j ≫ OrderDualInverseSystem.transitionMap DS hij) rfl

/-- Transition compatibility identifies the two composites of underived direct images. -/
def structurePushforwardCompIso {i j : I} (hij : i ≤ j) :
    (smallEtalePullback (OrderDualInverseSystem.transitionMap DX hij)).sheafPushforwardContinuous
          AddCommGrpCat.{u} (DX.obj (OrderDual.toDual i)).smallEtaleTopology
          (DX.obj (OrderDual.toDual j)).smallEtaleTopology ⋙
        (smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
          (DS.obj (OrderDual.toDual i)).smallEtaleTopology
          (DX.obj (OrderDual.toDual i)).smallEtaleTopology ≅
      (smallEtalePullback (g j)).sheafPushforwardContinuous AddCommGrpCat.{u}
          (DS.obj (OrderDual.toDual j)).smallEtaleTopology
          (DX.obj (OrderDual.toDual j)).smallEtaleTopology ⋙
        (smallEtalePullback (OrderDualInverseSystem.transitionMap DS hij)).sheafPushforwardContinuous
          AddCommGrpCat.{u} (DS.obj (OrderDual.toDual i)).smallEtaleTopology
          (DS.obj (OrderDual.toDual j)).smallEtaleTopology :=
  Functor.sheafPushforwardContinuousComp'
      (structureSiteCompIso DX DS g hg hij) AddCommGrpCat.{u}
      (DS.obj (OrderDual.toDual i)).smallEtaleTopology (DX.obj (OrderDual.toDual i)).smallEtaleTopology
      (DX.obj (OrderDual.toDual j)).smallEtaleTopology ≪≫
    (Functor.sheafPushforwardContinuousComp'
      (structureSiteCompIso_base DX DS g hij) AddCommGrpCat.{u}
      (DS.obj (OrderDual.toDual i)).smallEtaleTopology (DS.obj (OrderDual.toDual j)).smallEtaleTopology
      (DX.obj (OrderDual.toDual j)).smallEtaleTopology).symm

end HigherDirectImage.InverseSystem

/-- Sheafification on the cone point is also available on each constant-diagram stage. -/
instance conePointX_hasSheafify (i : I) :
    HasSheafify (((Functor.const (OrderDual I)).obj cX.pt).obj
        (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstanceAs (HasSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u})

/-- Weak sheafification on the cone point is available on each constant-diagram stage. -/
instance conePointX_hasWeakSheafify (i : I) :
    HasWeakSheafify (((Functor.const (OrderDual I)).obj cX.pt).obj
        (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u})

/-- Injective resolutions on the cone point are available on each constant-diagram stage. -/
instance conePointX_hasInjectiveResolutions (i : I) :
    HasInjectiveResolutions
      (Sheaf (((Functor.const (OrderDual I)).obj cX.pt).obj
          (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}) :=
  inferInstanceAs
    (HasInjectiveResolutions (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u}))

/-- Cone naturality and the transition counit give a comparison from pulled-back
transition direct image to pullback along the later projection. -/
def baseConePullbackMap (i j : I) (hij : i ≤ j)
    (G : Sheaf (DS.obj (OrderDual.toDual j)).smallEtaleTopology AddCommGrpCat.{u}) :
    (conePullback DS cS i).obj
      (((smallEtalePullback (OrderDualInverseSystem.transitionMap DS hij)).sheafPushforwardContinuous
        AddCommGrpCat.{u} (DS.obj (OrderDual.toDual i)).smallEtaleTopology
        (DS.obj (OrderDual.toDual j)).smallEtaleTopology).obj G) ⟶
      (conePullback DS cS j).obj G :=
  (conePullbackCompIso DS cS hij).inv.app _ ≫
    (conePullback DS cS j).map
      (((smallEtalePullback (OrderDualInverseSystem.transitionMap DS hij)).sheafAdjunctionContinuous
        AddCommGrpCat.{u} (DS.obj (OrderDual.toDual i)).smallEtaleTopology
        (DS.obj (OrderDual.toDual j)).smallEtaleTopology).counit.app G)

namespace HigherDirectImage.InverseSystem

end HigherDirectImage.InverseSystem

end AlgebraicGeometry.Scheme.Etale

end
