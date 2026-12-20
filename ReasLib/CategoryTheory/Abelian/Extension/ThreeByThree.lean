/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Ext

@[expose] public section

/-!
# Three-by-Three Diagrams of Extensions

This module packages the reusable data relating two composable short exact extensions.  The
right-hand pullback square is the canonical compact owner: in an abelian category it recovers the
usual commutative `3 x 3` diagram with exact rows and columns.
-/

namespace CategoryTheory

universe w v u

open Abelian Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : C}

namespace Extension

/-- Exact `3 x 3` data over composable extensions `S` and `T`.

The middle row is an extension of `T.E` by `A`; `middleColumnMap` compares its middle object with
that of `S`.  The left square commutes and the right square is a pullback. -/
@[stacks 0GSM]
structure ThreeByThree (S : Extension A B) (T : Extension B D) where
  /-- The middle short exact row. -/
  middleRow : Extension A T.E
  /-- The map from the middle object of the top row to that of the middle row. -/
  middleColumnMap : S.E ⟶ middleRow.E
  /-- Commutativity of the left square. -/
  left_comm : S.f ≫ middleColumnMap = middleRow.f
  /-- The right square is a pullback. -/
  right_pullback : IsPullback S.g middleColumnMap T.f middleRow.g

namespace ThreeByThree

variable {S : Extension A B} {T : Extension B D}

variable [HasExt.{w} C]

end ThreeByThree

end Extension

end

end CategoryTheory

-- The data owner and its principal construction and classification views.
