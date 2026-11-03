/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Split Distinguished Triangles

@stack 05QT

This leaf records the elementary split-triangle consequences that are not
already packaged by Mathlib's binary-biproduct triangle API.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CategoryTheory.Pretriangulated.SplitTriangle

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [CategoryTheory.Pretriangulated D]

end CategoryTheory.Pretriangulated.SplitTriangle
