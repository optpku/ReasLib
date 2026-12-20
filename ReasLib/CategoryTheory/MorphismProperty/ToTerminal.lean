/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Object properties induced by morphisms to a terminal object
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [HasTerminal C]

/-- The object property obtained from a morphism property by testing the canonical morphism to a
terminal object; this is the generic owner used in Remark 26.21.18. -/
@[stacks 0816 "absolute morphism property"]
def toTerminal (P : MorphismProperty C) : ObjectProperty C :=
  fun X ↦ P (terminal.from X)

variable (P : MorphismProperty C)

variable [HasPullbacks C]

end CategoryTheory.MorphismProperty
