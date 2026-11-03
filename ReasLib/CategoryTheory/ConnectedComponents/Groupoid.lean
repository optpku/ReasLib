/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ConnectedComponents
public import ReasLib.CategoryTheory.Zigzag.Groupoid
import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected components of a groupoid

The neutral zigzag criterion for a groupoid identifies the kernel of the connected-component
quotient with isomorphism of objects.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ConnectedComponents.mk

variable {J : Type u} [Category.{v} J] [IsGroupoid J]

end CategoryTheory.ConnectedComponents.mk
