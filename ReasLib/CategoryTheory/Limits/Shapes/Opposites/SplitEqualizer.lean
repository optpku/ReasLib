/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

/-!
# Split equalizers in opposite categories

An explicit split equalizer determines an explicit split coequalizer after passing to the
opposite category.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.IsSplitEqualizer

variable {C : Type u} [Category.{v} C]
variable {X Y W : C} {f g : X ⟶ Y} {ι : W ⟶ X}

end CategoryTheory.IsSplitEqualizer
