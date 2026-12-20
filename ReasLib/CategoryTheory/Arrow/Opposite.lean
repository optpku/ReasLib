/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Opposites of arrow categories

Mathlib constructs opposites for arbitrary comma categories.  This file specializes that
construction to arrows, exposing the variance and the exchanged source and target directly at
the `Arrow` layer.  In particular, a square `f ⟶ g` induces a square from the opposite of `g` to
the opposite of `f`.
-/

@[expose] public section

open Opposite

universe v u

namespace CategoryTheory.Arrow

variable (C : Type u) [Category.{v} C]

/-- The contravariant operation which reverses every arrow and every commutative square. -/
@[stacks 019Z "opposite-arrow functor"]
def opFunctor : (Arrow C)ᵒᵖ ⥤ Arrow Cᵒᵖ :=
  (Comma.opFunctor (𝟭 C) (𝟭 C)).leftOp

namespace opFunctor

end opFunctor

/-- The inverse operation, reversing an arrow and a square in the opposite category back into
the original category. -/
@[stacks 019Z "inverse opposite-arrow functor"]
def unopFunctor : Arrow Cᵒᵖ ⥤ (Arrow C)ᵒᵖ :=
  Comma.unopFunctor (𝟭 C) (𝟭 C)

namespace unopFunctor

end unopFunctor

/-- Reversing arrows identifies the opposite of `Arrow C` with `Arrow Cᵒᵖ`. -/
@[stacks 019Z "opposite-arrow category equivalence"]
def opEquivalence : (Arrow C)ᵒᵖ ≌ Arrow Cᵒᵖ :=
  (Comma.opEquiv (𝟭 C) (𝟭 C)).leftOp

namespace opEquivalence

end opEquivalence

namespace opFunctor

end opFunctor

namespace unopFunctor

end unopFunctor

end CategoryTheory.Arrow
