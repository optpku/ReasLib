/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.PseudoPullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice base changes of groupoid fibrations

The first projection of the explicit pseudo-pullback of a slice morphism and a morphism of
groupoid fibrations, bundled as a groupoid fibration over the slice category.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory

open BasedCategory

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback

end BasedCategory.PseudoPullback

end CategoryTheory
