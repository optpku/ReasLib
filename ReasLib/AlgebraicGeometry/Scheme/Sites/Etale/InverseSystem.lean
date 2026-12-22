/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.InverseSystem.Preorder
public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities

/-!
# Inverse images of abelian étale sheaves along affine-transition limits

This module owns the compatible abelian sheaf system on a directed inverse
system of schemes, together with the inverse-image diagram and colimit sheaf
`F = colim f_i⁻¹ F_i` on the small étale site of the limit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})

/-- The cone point is the value of the constant diagram at every index. -/
theorem conePoint_hasSheafify (c : Cone D)
    [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}] (i : I) :
    HasSheafify (((Functor.const (OrderDual I)).obj c.pt).obj
        (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstanceAs (HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u})

/-- Weak sheafification on the cone point, in constant-diagram form. -/
theorem conePoint_hasWeakSheafify (c : Cone D)
    [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}] (i : I) :
    HasWeakSheafify (((Functor.const (OrderDual I)).obj c.pt).obj
        (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u})

variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S)
    (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [hAdj : ∀ {S T : Scheme.{u}} (f : T ⟶ S),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{v}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

/-- Pullback of abelian sheaves along a transition of an `OrderDual`-indexed inverse system. -/
abbrev transitionPullback {i j : I} (hij : i ≤ j) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf (D.obj (OrderDual.toDual j)).smallEtaleTopology AddCommGrpCat.{v} :=
  (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafPullback
    AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology

namespace AbelianSheafSystem

variable {D : OrderDual I ⥤ Scheme.{u}}
variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]

end AbelianSheafSystem

variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable (c : Cone D)
variable [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]
variable [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]

/-- Pullback of abelian sheaves along a cone projection `f_i : X ⟶ X_i`. -/
def conePullback (i : I) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{v} :=
  @Functor.sheafPullback _ _ _ _
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) AddCommGrpCat.{v} _
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- The small étale pushforward along a cone projection is a right adjoint. -/
instance coneLeg_sheafPushforward_isRightAdjoint (i : I) :
    ((smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology).IsRightAdjoint :=
  hAdj (c.π.app (OrderDual.toDual i))

/-- Sheaf adjunction along a cone projection, with continuity supplied explicitly. -/
def coneLegSheafAdjunction (i : I) :
    (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPullback AddCommGrpCat.{v}
        (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology ⊣
      (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology :=
  @Functor.sheafAdjunctionContinuous
    (D.obj (OrderDual.toDual i)).Etale inferInstance
    c.pt.Etale inferInstance
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) AddCommGrpCat.{v} inferInstance
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- Composite cone pullbacks identify with pullback along the composite projection. -/
def conePullbackCompIso {i j : I} (hij : i ≤ j) :
    transitionPullback D hij ⋙ conePullback D c j ≅ conePullback D c i :=
  let mapEq :
      c.π.app (OrderDual.toDual j) ≫
          OrderDualInverseSystem.transitionMap D hij =
        c.π.app (OrderDual.toDual i) :=
    c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))
  let siteIso :
      smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ⋙
          smallEtalePullback (c.π.app (OrderDual.toDual j)) ≅
        smallEtalePullback (c.π.app (OrderDual.toDual i)) := by
    let etaleBaseChangeAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun pb hp =>
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hp⟩
    let etalePullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun {_} g _ => (inferInstance : HasPullback g f)⟩
    let f := c.π.app (OrderDual.toDual j)
    let g := OrderDualInverseSystem.transitionMap D hij
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance)
      c.pt (D.obj (OrderDual.toDual j)) (D.obj (OrderDual.toDual i)) f g
      (etaleBaseChangeAlong f) (etaleBaseChangeAlong g)
      (etalePullbacksAlong f) (etalePullbacksAlong g)
      (by infer_instance) (by infer_instance) (c.π.app (OrderDual.toDual i)) mapEq.symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafAdjunctionContinuous
      AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology)
    (coneLegSheafAdjunction D c j) (coneLegSheafAdjunction D c i)
    (@Functor.sheafPushforwardContinuousComp'
      (D.obj (OrderDual.toDual i)).Etale inferInstance
      (D.obj (OrderDual.toDual j)).Etale inferInstance
      c.pt.Etale inferInstance
      (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij))
      (smallEtalePullback (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback (c.π.app (OrderDual.toDual i))) siteIso
      AddCommGrpCat.{v} inferInstance
      (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology
      c.pt.smallEtaleTopology
      inferInstance
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i))))

end AlgebraicGeometry.Scheme.Etale

end
