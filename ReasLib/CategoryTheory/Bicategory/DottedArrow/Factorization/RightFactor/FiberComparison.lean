/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor.Pasting.Comparison

/-!
# Fibre comparison for iterated right factorization

This module re-exports the comparison layer for pasting dotted-arrow right
factorizations, together with the fibre categories of functors and isomorphisms
of categories. The right-factorization data come from the public pasting imports.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace DottedArrow

variable {B : Type u} [Bicategory.{w, v} B]
variable {T X Y Z : B} {z : T ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (sq : Bicategory.PseudoPullbackCone z (f ≫ g))

namespace Factorization

/- This namespace adds only the fibre comparison specific to iterated dotted-arrow pasting.
The category owner and its projection live in DottedArrow.Factorization, while optional
groupoid-fibration infrastructure lives in the corresponding InGroupoids leaf. -/

section FiberComparisonImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end FiberComparisonImplementation

end Factorization

end DottedArrow

end CategoryTheory
