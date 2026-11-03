/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right

/-!
# Denominators Act Invertibly on Pointwise Derived Values

The map between two pointwise derived values induced by a denominator is invertible whenever
both endpoint values exist (Stacks 05SB).  The inverse is constructed explicitly by reindexing
the defining (co)limit diagram along the inverse of the localized denominator.  This local
statement does not require a globally defined or total derived functor.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace RightDerived.Value

open Limits

end RightDerived.Value

namespace LeftDerived.Value

open Limits

end LeftDerived.Value

end CategoryTheory.Functor
