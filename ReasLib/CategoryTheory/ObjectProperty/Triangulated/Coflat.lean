/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Representably coflat functors and triangulated subcategories

This module re-exports representably flat and coflat functors. A functor `F` is representably
coflat when the category of arrows from `F` to each target object is filtered.
It also re-exports the theory of triangulated subcategories specified by object properties,
including their inherited pretriangulated structures and the morphisms whose cones belong to
such a subcategory up to isomorphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.ObjectProperty
