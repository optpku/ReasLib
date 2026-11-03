/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Quotient.NatTrans
public import ReasLib.CategoryTheory.Pro.Value
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pro-zero vertices in sequential systems of distinguished triangles

If the third vertex system of a sequential system of distinguished triangles has pro-value zero,
then the natural transformations between the first two vertices represent a pro-isomorphism.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.Pretriangulated
open scoped CategoryTheory ZeroObject

universe u v

namespace CategoryTheory.Pro.Sequential.Distinguished.ProZero

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end CategoryTheory.Pro.Sequential.Distinguished.ProZero
