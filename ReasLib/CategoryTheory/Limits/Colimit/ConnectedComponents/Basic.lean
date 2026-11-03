/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.CategoryTheory.ConnectedComponents

/-!
# The connected-component colimit cocone

An arbitrary diagram on `J` has a canonical cocone whose point is the coproduct of the colimits
of its restrictions to the connected components of `J`.
-/

@[expose] public section

open CategoryTheory

universe v u vJ uJ

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type u} [Category.{v} C]

namespace componentColimitCocone

end componentColimitCocone

namespace componentColimitCocone

end componentColimitCocone

end CategoryTheory.Limits
