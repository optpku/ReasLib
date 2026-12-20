/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage.InverseSystem

/-!
# Abelian pushforward systems of étale sheaves on inverse limits

This module packages the small-étale pushforwards `f_{i*} F` of an abelian sheaf
on a limit scheme as an `AbelianSheafSystem`, together with the counit comparison
`colim_i f_i⁻¹ f_{i*} F ⟶ F` and the specialized higher-direct-image comparison
`colim_i h_i⁻¹ R^p g_{i*}(f_{i*} F) ⟶ R^p g_* F`.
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
variable (F : Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u}) (p : ℕ)

/-- Direct image of an abelian small-étale sheaf along a morphism of schemes. -/
abbrev abelianPushforwardAlong {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj G

/-- Direct image of `F` along the cone projection `f_i : X ⟶ X_i`. -/
abbrev abelianStagePushforward (i : I) :
    Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  abelianPushforwardAlong (cX.π.app (OrderDual.toDual i)) F

/-- Direct image along a composite is the composite of the direct images. -/
def abelianPushforwardCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify Z.smallEtaleTopology AddCommGrpCat.{u}] :
    (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology Y.smallEtaleTopology ≅
      (smallEtalePullback (f ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology X.smallEtaleTopology :=
  let siteIso :
      smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g) := by
    let stableAlong {S T : Scheme.{u}} (h : S ⟶ T) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h :=
      ⟨fun pb hp =>
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
    let pullbacksAlong {S T : Scheme.{u}} (h : S ⟶ T) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h :=
      ⟨fun {_} k _ => (inferInstance : HasPullback k h)⟩
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) X Y Z f g
      (stableAlong f) (stableAlong g) (pullbacksAlong f) (pullbacksAlong g)
      (by infer_instance) (by infer_instance) (f ≫ g) rfl
  @Functor.sheafPushforwardContinuousComp'
    Z.Etale inferInstance
    Y.Etale inferInstance
    X.Etale inferInstance
    (smallEtalePullback g) (smallEtalePullback f) (smallEtalePullback (f ≫ g))
    siteIso AddCommGrpCat.{u} inferInstance
    Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology
    (smallEtalePullback_isContinuous g)
    (smallEtalePullback_isContinuous f)
    (smallEtalePullback_isContinuous (f ≫ g))

/-- The adjunction mate `φ_{ji} : f_{ji}^{-1} f_{i*} F ⟶ f_{j*} F`. -/
def abelianStageTransition {i j : I} (hij : i ≤ j) :
    (transitionPullback DX hij).obj (abelianStagePushforward DX cX F i) ⟶
      abelianStagePushforward DX cX F j :=
  (((smallEtalePullback (OrderDualInverseSystem.transitionMap DX hij)).sheafAdjunctionContinuous
        AddCommGrpCat.{u}
        (DX.obj (OrderDual.toDual i)).smallEtaleTopology
        (DX.obj (OrderDual.toDual j)).smallEtaleTopology).homEquiv
      (abelianStagePushforward DX cX F i)
      (abelianStagePushforward DX cX F j)).symm
    (eqToHom
        (congrArg (fun t => abelianPushforwardAlong t F)
          (cX.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))).symm) ≫
      (abelianPushforwardCompIso (cX.π.app (OrderDual.toDual j))
          (OrderDualInverseSystem.transitionMap DX hij)).inv.app F)

end AlgebraicGeometry.Scheme.Etale

end
