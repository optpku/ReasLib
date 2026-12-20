/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Singleton fixed-target families

This leaf exposes Mathlib's fully faithful singleton inclusion on slice categories and its
degreewise application to augmented simplicial objects.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits
open scoped CategoryTheory.SemiRepresentableFamily

namespace SemiRepresentableFamily.OverFamily

variable {C : Type u} [Category.{v} C]

/-- The fully faithful inclusion of an object over `X` as a singleton fixed-target family. -/
abbrev singletonFunctor (X : C) :
    CategoryTheory.Over X ⥤ SemiRepresentableFamily.OverFamily.{v, u, w} X :=
  FormalCoproduct.incl (CategoryTheory.Over X)

/-- The singleton functor agrees with the arrow-based singleton-family constructor. -/
@[simp] theorem singletonFunctor_obj (X : C) (Y : CategoryTheory.Over X) :
    (singletonFunctor.{w} X).obj Y = singleton Y.hom := by
  rfl

/-- The singleton functor has the unique map between its singleton index types. -/
@[simp] theorem singletonFunctor_map_f (X : C)
    {Y Z : CategoryTheory.Over X} (f : Y ⟶ Z) :
    ((singletonFunctor.{w} X).map f).f = fun _ ↦ PUnit.unit := by
  rfl

/-- The sole component of a mapped singleton family is the original slice morphism. -/
@[simp] theorem singletonFunctor_map_phi (X : C)
    {Y Z : CategoryTheory.Over X} (f : Y ⟶ Z)
    (i : ((singletonFunctor.{w} X).obj Y).index) :
    ((singletonFunctor.{w} X).map f).φ i = f := by
  rfl

end SemiRepresentableFamily.OverFamily

namespace SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]

end SimplicialObject.Augmented

end CategoryTheory
