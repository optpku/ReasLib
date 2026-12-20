/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproduct-preserving right-exact functors on right modules

For a ring `A` and a category `B` with coproducts, this module defines the
full subcategory of right-exact functors from right `A`-modules to `B` that
preserve coproducts. Right modules are viewed as left modules over the opposite
ring, and coproduct preservation is expressed as preservation of colimits of
discrete diagrams indexed by types in the module universe.
-/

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
