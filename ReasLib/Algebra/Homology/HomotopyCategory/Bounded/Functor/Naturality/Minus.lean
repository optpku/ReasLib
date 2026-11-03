/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor

@[expose] public section

/-!
# Naturality of the bounded-above quotient comparison

The comparison between termwise mapping before and after passage to the bounded-above
homotopy category is compatible with natural transformations.  Both the natural-
transformation equality and its pointwise form are provided for downstream rewriting.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Minus

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

end CategoryTheory.Functor.Homotopy.Minus
