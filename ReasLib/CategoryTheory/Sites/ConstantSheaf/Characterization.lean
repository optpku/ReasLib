/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Characterizations of constant sheaves

This module re-exports Mathlib's constant sheaf functor, which sheafifies constant
presheaves and is left adjoint to evaluation at a terminal object. It also re-exports
the definition of a constant sheaf as one in the essential image of this functor and
the counit criterion for constancy when the functor is fully faithful. The exported
results relate constancy across dense subsite equivalences and under postcomposition
with suitable functors on the coefficient categories.
-/

@[expose] public section

universe u v w w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Sheaf

end Sheaf

end CategoryTheory
