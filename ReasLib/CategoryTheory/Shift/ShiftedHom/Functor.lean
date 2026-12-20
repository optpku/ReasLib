/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Functor.Currying
public import ReasLib.Algebra.Module.ULift
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of Shifted Morphisms by Functors

This leaf packages the canonical action of a shift-compatible functor on shifted morphisms.
The functorial linear map is the basic owner; an equivalence and chosen endpoint
identifications then give a linear equivalence between arbitrary shifted Hom modules.
-/

@[expose] public section

noncomputable section

universe uR vC uC vD uD vE uE vS

namespace CategoryTheory

variable {R : Type uR} [Ring R]
variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasShift C ℤ] [HasShift D ℤ]

/-- Transport a shifted morphism by a shift-compatible functor and chosen identifications of
both endpoint images. -/
@[stacks 0G1X "shifted Hom transport by a compatible functor"]
def Functor.shiftedHomMap (F : CategoryTheory.Functor C D) [F.CommShift ℤ]
    {X X' : C} {Y Y' : D} (hX : F.obj X ≅ Y) (hY : F.obj X' ≅ Y')
    (n : ℤ) : ShiftedHom X X' n → ShiftedHom Y Y' n :=
  fun f ↦ hX.inv ≫ ShiftedHom.map f F ≫ (shiftFunctor D n).map hY.hom

/-- The shifted-Hom bifunctor, with its two endpoints ordered as source and target. -/
@[stacks 0G1X "linear shifted Hom bifunctor"]
def ShiftedHom.bifunctor
    (R : Type uR) [Ring R] (C : Type uC) [Category.{vC} C]
    [Preadditive C] [CategoryTheory.Linear R C] [HasShift C ℤ] (n : ℤ) :
    Cᵒᵖ × C ⥤ ModuleCat.{vC} R :=
  Functor.uncurry.obj (ShiftedHom.linearCoyoneda R C n)

/-- A universe-lifted shifted-Hom bifunctor.  The lift is explicit so that a functor between
categories with different Hom universes still has a single module-valued codomain. -/
@[stacks 0G1X "universe-lifted linear shifted Hom bifunctor"]
def ShiftedHom.uliftBifunctor
    (R : Type uR) [Ring R] (C : Type uC) [Category.{vC} C]
    [Preadditive C] [CategoryTheory.Linear R C] [HasShift C ℤ]
    (n : ℤ) : Cᵒᵖ × C ⥤ ModuleCat.{max vC uE} R :=
  ShiftedHom.bifunctor R C n ⋙ ModuleCat.uliftFunctor.{uE} R

namespace Equivalence

variable {R : Type uR} [Ring R]
variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasShift C ℤ] [HasShift D ℤ]

/-- Transport a shifted morphism along an equivalence and chosen identifications of both
endpoints. -/
@[stacks 09S9 "shifted Hom transport along an equivalence"]
def shiftedHomMap (e : C ≌ D) [e.functor.CommShift ℤ]
    {X X' : C} {Y Y' : D} (hX : e.functor.obj X ≅ Y)
    (hY : e.functor.obj X' ≅ Y') (n : ℤ) :
    ShiftedHom X X' n → ShiftedHom Y Y' n :=
  e.functor.shiftedHomMap hX hY n

/-- Pull an identification of a forward image back to an identification from the chosen
quasi-inverse image. -/
@[stacks 09S9 "inverse endpoint identification for shifted Hom"]
def inverseObjIso (e : C ≌ D) {X : C} {Y : D}
    (h : e.functor.obj X ≅ Y) : e.inverse.obj Y ≅ X :=
  e.inverse.mapIso h.symm ≪≫ (e.unitIso.app X).symm

/-- The explicit inverse transport on shifted morphisms. -/
@[stacks 09S9 "inverse shifted Hom transport"]
noncomputable def shiftedHomInverseMap (e : C ≌ D) [e.functor.CommShift ℤ]
    {X X' : C} {Y Y' : D} (hX : e.functor.obj X ≅ Y)
    (hY : e.functor.obj X' ≅ Y') (n : ℤ) :
    ShiftedHom Y Y' n → ShiftedHom X X' n :=
  -- Local instance justification (instance diamond): mathlib exposes the canonical inverse
  -- shift structure as a `def`; keeping it local avoids competing with specialized inverses.
  letI := e.commShiftInverse ℤ
  e.inverse.shiftedHomMap (e.inverseObjIso hX) (e.inverseObjIso hY) n

end Equivalence

end CategoryTheory
