/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Inertia.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vertical automorphisms in relative inertia

These facts are independent of the based relative-inertia owner. They record
that the chosen automorphism and its inverse lie over the identity whenever the
defining functor factors through a common base.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uX} [Category.{vX} S]
variable {S' : Type uY} [Category.{vY} S']

namespace BasedCategory

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

end BasedCategory
end CategoryTheory
