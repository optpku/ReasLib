/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation.RightExact
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension.RightExact
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u w z

namespace CategoryTheory.ModuleCat

/-- Right-exact functors from right `A`-modules to `B` that preserve coproducts indexed by
types in the module universe. -/
def rightExactPreservesCoproducts (A : Type u) [Ring A] (B : Type w)
    [Category.{z} B] [HasCoproducts.{u} B] :
    ObjectProperty (ModuleCat.{u} Aᵐᵒᵖ ⥤ᵣ B) :=
  fun F ↦ ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F.obj

/-- Coproduct-preserving right-exact functors from right `A`-modules to `B`. -/
abbrev RightExactCoproductPreservingFunctor (A : Type u) [Ring A] (B : Type w)
    [Category.{z} B] [HasCoproducts.{u} B] :=
  (rightExactPreservesCoproducts A B).FullSubcategory

end CategoryTheory.ModuleCat
