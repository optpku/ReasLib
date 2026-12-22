/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport

/-!
# Stalk comparison for étale lower shriek versus compactly supported fibre sections

If `f : X ⟶ Y` is separated and locally of finite type, the stalk of `f_! F`
at a geometric point `ȳ` compares with `H^0_c` of the restriction of `F` to the
geometric fibre `ȳ ×_Y X`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)

/-- The geometric fibre `X_ȳ = ȳ ×_Y X` as a scheme over the algebraically
closed field of `ȳ`. This is `Over.mk` of `pullback.fst ȳ.hom f`, i.e. the
same chosen representative as `Hom.geometricFiber`. -/
abbrev geometricFiberOverField : SchemeOverField ybar.K :=
  { left := pullback ybar.hom f, right := ⟨⟨⟩⟩, hom := pullback.fst ybar.hom f }

-- Keep the geometric lifts private while allowing their use in the public restriction map.
set_option backward.privateInPublic true in
/-- The scheme morphism from the geometric fibre `ȳ ×_Y X` to the base change
`X_U` of an étale object `U` of `Y` along `f`, induced by a lift of `ȳ` to
`U`. -/
private def geometricFiberToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    pullback ybar.hom f ⟶ ((smallEtalePullback f).obj U).left :=
  pullback.lift (pullback.fst ybar.hom f ≫ x.left) (pullback.snd ybar.hom f) (by
    calc
      (pullback.fst ybar.hom f ≫ x.left) ≫ U.hom =
          pullback.fst ybar.hom f ≫ (x.left ≫ U.hom) := Category.assoc _ _ _
      _ = pullback.fst ybar.hom f ≫ ybar.hom :=
        congrArg (fun lift ↦ pullback.fst ybar.hom f ≫ lift) (Over.w x)
      _ = pullback.snd ybar.hom f ≫ f := pullback.condition)

set_option backward.privateInPublic true in
/-- The morphism of small-étale objects of the geometric fibre from the identity
object to the base change of `U` along the fibre inclusion `X_ȳ ⟶ X`. -/
private def geometricFiberIdentityToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    globalEtale (pullback ybar.hom f) ⟶
      (smallEtalePullback (pullback.snd ybar.hom f)).obj
        ((smallEtalePullback f).obj U) := by
  refine (Scheme.Etale.forgetFullyFaithful (pullback ybar.hom f)).preimage ?_
  refine CategoryTheory.Over.homMk
    (pullback.lift (geometricFiberToBaseChange f ybar x) (𝟙 (pullback ybar.hom f)) (by
      change geometricFiberToBaseChange f ybar x ≫ pullback.snd U.hom f =
        𝟙 (pullback ybar.hom f) ≫ pullback.snd ybar.hom f
      exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)) ?_
  exact pullback.lift_snd _ _ _

variable [IsSeparated f] [LocallyOfFiniteType f]

-- The geometric lift remains private; only its composite defining restriction is public.
set_option backward.privateInPublic true in
/-- Component of the abelian comparison on an étale neighbourhood of `ȳ`: pull a
section of `f_* F` on `U` back to a global section of `F|_{X_ȳ}`. -/
def etaleAbelianPushforwardSectionToGeometricFiberSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    ((smallEtalePushforwardAb.{u, u} f).obj F).obj.obj (op U) ⟶
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) :=
  ((((smallEtalePullback (pullback.snd ybar.hom f)).sheafAdjunctionContinuous
          AddCommGrpCat.{u} X.smallEtaleTopology
          (pullback ybar.hom f).smallEtaleTopology).unit.app F).hom.app
      (op ((smallEtalePullback f).obj U))) ≫
    ((smallEtalePullback (pullback.snd ybar.hom f)).sheafPushforwardContinuousObjObjIso
        AddCommGrpCat.{u} (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        ((smallEtalePullback f).obj U)).hom ≫
    (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.map
      (op (geometricFiberIdentityToBaseChange f ybar x))

end

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

end AlgebraicGeometry.Scheme.Etale

end
