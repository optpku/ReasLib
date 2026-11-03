/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Colimit maps from sequential diagrams

This file packages the common construction of a morphism out of the colimit of
`Functor.ofSequence`.  It keeps the one-step compatibility condition as the
input, matching the API of `NatTrans.ofSequence`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

namespace ofSequence

namespace constCocone

end constCocone

namespace colimitDesc

end colimitDesc

end ofSequence

end CategoryTheory.Functor
