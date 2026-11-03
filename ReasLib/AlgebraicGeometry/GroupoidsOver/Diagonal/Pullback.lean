/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Chosen
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice.Chosen
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Diagonal.Isom
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange

/-!
# Relative Isom fibre square of a groupoid-fibred diagonal

The 2-Yoneda lift `a = (x, x', α)` of a `T`-point of `X ×_Y X` and the
canonical diagonal `Δ_f` have a 2-fibre product whose presheaf of fibrewise
isomorphism classes over `T` has canonical comparison maps to
`Isom_X(x, x')`, `T`, and `Isom_Y(f(x), f(x'))`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor
open FiberedCategoryOver.Groupoids
open Bicategory
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

-- Public constructions use private implementation data. This compatibility option
-- permits those references while keeping the one-use comparison functions private.
set_option backward.privateInPublic true

/-- The identity-slice object of `T` over itself, as a section of the lifted Yoneda
presheaf. -/
def basePoint {T : Over S} (T' : Over T) :
    (yoneda.obj (Over.mk (𝟙 T)) ⋙ uliftFunctor.{u + 1, u}).obj (op T') :=
  ULift.up (Over.homMk T'.hom (Category.comp_id T'.hom))

end CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
