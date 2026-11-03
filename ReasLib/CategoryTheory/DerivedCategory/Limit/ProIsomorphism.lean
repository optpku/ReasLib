/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived limits and pro-isomorphisms

This leaf owns the invariant form of the non-canonical uniqueness statement for sequential
derived limits.  The public hypothesis is a morphism in the pro-category; a monotone level
representative is implementation data and is intentionally absent from the theorem surface.
@stack 0H9L
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.IsDerivedLimit

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)]
  [Pretriangulated D] [IsTriangulated D]

end CategoryTheory.IsDerivedLimit

end
