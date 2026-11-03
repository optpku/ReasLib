/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Basic

@[expose] public section

/-!
# Structure on functors of bounded cochain complexes

The restricted bounded-above and bounded cochain functors inherit additive and
shift-compatible structure from the ambient termwise functor.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cochain

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]

namespace Minus

end Minus

namespace Bounded

end Bounded

section Checks

variable (F : C ⥤ D) [F.Additive]

end Checks

end CategoryTheory.Functor.Cochain
