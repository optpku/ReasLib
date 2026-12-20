/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt

/-!
# Splittings of first-order thickenings of ringed spaces

A retraction of a first-order thickening identifies the direct image of the
structure sheaf with the square-zero extension by its ideal module.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- Direct image of the structure sheaf of `X'` along a morphism `π : X' ⟶ X`. -/
abbrev pushforwardSheaf {X X' : RingedSpace.{u}} (π : X' ⟶ X) :
    TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} π.hom.base).obj X'.sheaf

/-- The open `π⁻¹ U`, viewed as an object of the opposite category of opens of `X'`. -/
abbrev preimageOp {X X' : RingedSpace.{u}} (π : X' ⟶ X) (U : (Opens X)ᵒᵖ) : (Opens X')ᵒᵖ :=
  op ((Opens.map π.hom.base).obj (unop U))

/-- The objectwise identification of `π_* 𝒪_{X'}` with sections of `𝒪_{X'}` on `π⁻¹ U`. -/
def pushforwardSheafApp {X X' : RingedSpace.{u}} (π : X' ⟶ X) (U : (Opens X)ᵒᵖ) :
    X'.sheaf.obj.obj (preimageOp π U) ⟶ (pushforwardSheaf π).obj.obj U :=
  𝟙 _

/-- Pushforward of `𝒪_X` along `i ≫ π` compared with pushforward along the identity. -/
def retractionPushforwardEq {X X' : RingedSpace.{u}} {i : X ⟶ X'} {π : X' ⟶ X}
    (hπ : i ≫ π = 𝟙 X) :
    (i ≫ π).hom.base _* X.presheaf ≅ (𝟙 X : X ⟶ X).hom.base _* X.presheaf :=
  TopCat.Presheaf.pushforwardEq (congrArg (fun f : X ⟶ X ↦ f.hom.base) hπ) X.presheaf

/-- The identification `π_* i_* 𝒪_X ≅ 𝒪_X` induced by `i ≫ π = 𝟙 X`. -/
def retractionPushforwardHom {X X' : RingedSpace.{u}} {i : X ⟶ X'} {π : X' ⟶ X}
    (hπ : i ≫ π = 𝟙 X) :
    (TopCat.Sheaf.pushforward CommRingCat.{u} π.hom.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} i.hom.base).obj X.sheaf) ⟶
      X.sheaf :=
  ObjectProperty.homMk (retractionPushforwardEq hπ).hom

/-- The transported structure-sheaf map `π_* 𝒪_{X'} ⟶ 𝒪_X` obtained from `i^♯`. -/
def transportedISharp {X X' : RingedSpace.{u}} (i : X ⟶ X') (π : X' ⟶ X)
    (hπ : i ≫ π = 𝟙 X) :
    pushforwardSheaf π ⟶ X.sheaf :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} π.hom.base).map (commRingSheafPushforwardMap i) ≫
    retractionPushforwardHom hπ

/-- Comparison `π_* Ker(i^♯) ⟶ ℐ` assembled from the pullback-pushforward unit, composition,
and the retraction `i ≫ π = 𝟙 X`. -/
def kernelPushforwardHom {X X' : RingedSpace.{u}} {i : X ⟶ X'} [IsFirstOrderThickening i]
    (π : X' ⟶ X) (hπ : i ≫ π = 𝟙 X) :
    (π _*).obj (kernelIdealSheaf i) ⟶ idealModule i :=
  (π _*).map ((pullbackPushforwardAdjunction i).unit.app (kernelIdealSheaf i)) ≫
    (pushforwardCompIso i π).inv.app (idealModule i) ≫
      eqToHom (congrArg (fun f : X ⟶ X ↦ (f _*).obj (idealModule i)) hπ) ≫
        idPushforwardHom (idealModule i)

namespace IsFirstOrderThickening

end IsFirstOrderThickening

end AlgebraicGeometry.RingedSpace
