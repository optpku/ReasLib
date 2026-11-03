/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.StrongTrans.Forget.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps

/-!
# Computations for the stable relative-inertia forgetful transformation

This leaf exposes the object component of the strong transformation.  The underlying functor and
object/morphism formulas are inherited from the neutral relative-inertia forgetful map.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma.forget.strongTrans

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.RelativeInertia.pseudoComma.forget.strongTrans

end CategoryTheory
