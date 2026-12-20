/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafSystem
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Stagewise direct images of an étale sheaf

Given a cone over an inverse system of schemes, a sheaf of sets on the
small étale site of its vertex can be pushed forward to each stage. The
transition maps for these sheaves are adjoint to the direct-image
composition comparisons. Pulling the stage sheaves back to the vertex
gives maps between the resulting sheaves, and the counits to the original
sheaf are compatible with these maps.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite

noncomputable section

universe uI u

namespace AlgebraicGeometry.Scheme.Etale.SheafSystem

variable {I : Type uI} [Preorder I]
variable {D : PreorderInverseSystem I Scheme.{u}}
variable {c : Cone D}

/-- Direct image of a sheaf on the limit along the stage projection `π_i`. -/
noncomputable abbrev stagePushforward
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) (i : I) :
    Sheaf (D.obj (op i)).smallEtaleTopology (Type (u + 1)) :=
  pushforwardAlong (c.π.app (op i)) F

/-- The adjunction mate associated to a transition of the inverse system. -/
noncomputable def stageTransition
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) {i j : I} (hij : i ≤ j) :
    (pullback D hij).obj (stagePushforward F i) ⟶ stagePushforward F j :=
  (((smallEtalePullback (D.transitionMap hij)).sheafAdjunctionContinuous (Type (u + 1))
        (D.obj (op i)).smallEtaleTopology (D.obj (op j)).smallEtaleTopology).homEquiv
      (stagePushforward F i) (stagePushforward F j)).symm
    (eqToHom (congrArg (fun t => pushforwardAlong t F) (c.w (homOfLE hij).op).symm) ≫
      (pushforwardCompIso (c.π.app (op j)) (D.transitionMap hij)).inv.app F)

/-- Inverse image of the stage pushforward along the same projection. -/
noncomputable abbrev stagePullbackPushforward
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) (i : I) :
    Sheaf c.pt.smallEtaleTopology (Type (u + 1)) :=
  pullbackAlong (c.π.app (op i)) (stagePushforward F i)

/-- The adjunction counit from the pulled-back stage pushforward to the original sheaf. -/
noncomputable abbrev stageCounit
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) (i : I) :
    stagePullbackPushforward F i ⟶ F :=
  counitAlong (c.π.app (op i)) F

/-- The structure map between pulled-back stage pushforwards. -/
noncomputable def colimitDiagramMap
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) {i j : I} (hij : i ≤ j) :
    stagePullbackPushforward F i ⟶ stagePullbackPushforward F j :=
  eqToHom (congrArg (fun t => pullbackAlong t (stagePushforward F i))
      (c.w (homOfLE hij).op).symm) ≫
    (pullbackSheafCompIso (c.π.app (op j)) (D.transitionMap hij)).hom.app
      (stagePushforward F i) ≫
    pullbackAlongMap (c.π.app (op j)) (stageTransition F hij)

set_option backward.isDefEq.respectTransparency false in
private theorem counitAlong_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (hp : f ≫ g = p)
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    eqToHom (congrArg (fun t => pullbackAlong t (pushforwardAlong p F)) hp.symm) ≫
        (pullbackSheafCompIso f g).hom.app (pushforwardAlong p F) ≫
        pullbackAlongMap f
          ((((smallEtalePullback g).sheafAdjunctionContinuous (Type (u + 1))
              Z.smallEtaleTopology Y.smallEtaleTopology).homEquiv
            (pushforwardAlong p F) (pushforwardAlong f F)).symm
            (eqToHom (congrArg (fun t => pushforwardAlong t F) hp.symm) ≫
              (pushforwardCompIso f g).inv.app F)) ≫
        counitAlong f F = counitAlong p F := by
  subst p
  simp only [eqToHom_refl, Category.id_comp]
  let a₁ := (smallEtalePullback g).sheafAdjunctionContinuous (Type (u + 1))
    Z.smallEtaleTopology Y.smallEtaleTopology
  let a₂ := (smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology
  let a₃ := (smallEtalePullback (f ≫ g)).sheafAdjunctionContinuous (Type (u + 1))
    Z.smallEtaleTopology X.smallEtaleTopology
  have h := conjugateEquiv_counit_symm a₃ (a₁.comp a₂) (pushforwardCompIso f g).inv F
  change _ = (Adjunction.leftAdjointCompIso a₁ a₂ a₃ (pushforwardCompIso f g)).hom.app
    (pushforwardAlong (f ≫ g) F) ≫ a₃.counit.app F at h
  change (Adjunction.leftAdjointCompIso a₁ a₂ a₃ (pushforwardCompIso f g)).inv.app
      (pushforwardAlong (f ≫ g) F) ≫
        ((smallEtalePullback f).sheafPullback (Type (u + 1))
          Y.smallEtaleTopology X.smallEtaleTopology).map
            ((a₁.homEquiv _ _).symm ((pushforwardCompIso f g).inv.app F)) ≫
        a₂.counit.app F = a₃.counit.app F
  calc
    _ = (Adjunction.leftAdjointCompIso a₁ a₂ a₃ (pushforwardCompIso f g)).inv.app
        (pushforwardAlong (f ≫ g) F) ≫
          (((smallEtalePullback g).sheafPullback (Type (u + 1))
            Z.smallEtaleTopology Y.smallEtaleTopology ⋙
              (smallEtalePullback f).sheafPullback (Type (u + 1))
                Y.smallEtaleTopology X.smallEtaleTopology).map
                  ((pushforwardCompIso f g).inv.app F) ≫ (a₁.comp a₂).counit.app F) := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Adjunction.comp_counit_app]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      simp only [Functor.comp_map, Category.assoc]
    _ = (Adjunction.leftAdjointCompIso a₁ a₂ a₃ (pushforwardCompIso f g)).inv.app
        (pushforwardAlong (f ≫ g) F) ≫
          ((Adjunction.leftAdjointCompIso a₁ a₂ a₃ (pushforwardCompIso f g)).hom.app
            (pushforwardAlong (f ≫ g) F) ≫ a₃.counit.app F) := congrArg (fun t => _ ≫ t) h
    _ = a₃.counit.app F := by simp

/-- The counit legs form a cocone over the pulled-back stage pushforward diagram. -/
theorem stageCounit_naturality
    (F : Sheaf c.pt.smallEtaleTopology (Type (u + 1))) {i j : I} (hij : i ≤ j) :
    colimitDiagramMap F hij ≫ stageCounit F j = stageCounit F i :=
  counitAlong_comp (c.π.app (op j)) (D.transitionMap hij) (c.π.app (op i))
    (c.w (homOfLE hij).op) F

variable [HasColimitsOfShape I (Sheaf c.pt.smallEtaleTopology (Type (u + 1)))]

end AlgebraicGeometry.Scheme.Etale.SheafSystem

