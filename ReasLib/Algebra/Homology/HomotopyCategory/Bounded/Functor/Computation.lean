/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor

@[expose] public section

/-!
# Computation for cochain-to-homotopy comparisons

The comparison between termwise mapping before and after passage to a bounded homotopy
category is determined, after forgetting boundedness, by Mathlib's ambient factorization
isomorphism.
-/

open CategoryTheory
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end CategoryTheory.Functor.Homotopy
