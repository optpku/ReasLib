/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.TypeValued.Over

/-!
# Fibers at localized site points

This module compares the fiber at a point of a slice site with the fiber at
the ambient point.  The comparison is independent of the choice of
coefficients: it applies to every target category with the colimits used by a
point fiber.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe u v w a b

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.OverFiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [LocallySmall.{w} C]
variable {A : Type a} [Category.{b} A] [HasColimitsOfSize.{w, w} A]

/-- The colimit comparison for the fiber of a presheaf after localizing a point at
`x : p.fiber.obj U`.  Restriction along `Over.forget U`, followed by the fiber at `p.over x`,
computes the original fiber at `p`. -/
noncomputable def presheafObjIso
    (p : GrothendieckTopology.Point.{w} J) {U : C} (x : p.fiber.obj U) (P : Cᵒᵖ ⥤ A) :
    (p.over x).presheafFiber.obj ((Over.forget U).op ⋙ P) ≅ p.presheafFiber.obj P := by
  let e := FunctorToTypes.FromOverFunctor.elementsEquivalence p.fiber x
  let t :=
    (p.presheafFiberCocone P).whisker (Over.forget (p.fiber.elementsMk U x)).op
  have ht : IsColimit t :=
    (Functor.Final.isColimitWhiskerEquiv
      (Over.forget (p.fiber.elementsMk U x)).op (p.presheafFiberCocone P)).symm
      (p.isColimitPresheafFiberCocone P)
  have ht' : IsColimit (t.whisker e.functor.op) :=
    (Functor.Final.isColimitWhiskerEquiv e.functor.op t).symm ht
  let c := (p.over x).isColimitPresheafFiberCocone ((Over.forget U).op ⋙ P)
  simpa [e, t, FunctorToTypes.FromOverFunctor.elementsEquivalence] using
    IsColimit.coconePointUniqueUpToIso c ht'

end CategoryTheory.GrothendieckTopology.Point.OverFiber
