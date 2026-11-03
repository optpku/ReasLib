/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.K0.GrothendieckGroup
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

/-!
# Additivity in Triangulated Grothendieck Groups

This file records the standard object-class computations that follow from the
distinguished-triangle relations defining `TriangulatedK0`.
-/

open CategoryTheory.Limits
open scoped CategoryTheory
open scoped ZeroObject

universe v u

namespace CategoryTheory.TriangulatedK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

end CategoryTheory.TriangulatedK0
