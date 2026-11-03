/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Shift
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated

@[expose] public section

/-!
# Triangulated Domains of Definition for Pointwise Derived Functors

This leaf specializes the general full-subcategory localization API to the object properties
where pointwise derived values are defined.  It provides the zero, triangle, shift, and
localization-factorization interfaces needed by applications without making them depend on the
Chapter 13 presentation.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits Localization MorphismProperty ObjectProperty Pretriangulated
open scoped ZeroObject

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [_root_.CategoryTheory.IsTriangulated D]
  (F : D ⥤ D') (S : MorphismProperty D)

end CategoryTheory
