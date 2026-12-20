/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Fiber
public import ReasLib.CategoryTheory.DisplayedCategory.NatTrans

/-!
# Displayed natural transformations on intrinsic fibers

A displayed natural transformation over the identity transformation of any base functor restricts
to an ordinary natural transformation on every intrinsic fiber.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}
variable {F : C ⥤ C'}
variable {Phi Psi Chi : DisplayedFunctor D E F}

namespace DisplayedNatTrans

/-- The component of an identity-base displayed transformation in an intrinsic fiber. -/
def fiberApp (eta : DisplayedNatTrans Phi Psi (𝟙 F)) (X : C)
    (x : DisplayedCategory.Fiber D X) :
    E.Hom (𝟙 (F.obj X)) (Phi.obj x) (Psi.obj x) :=
  DisplayedCategory.Hom.cast E (by simp) (eta.app x)

namespace fiberApp

end fiberApp

end DisplayedNatTrans

end CategoryTheory
