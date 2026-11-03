/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Stage.Differential
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Stage.Triangle
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Tail.Basic

/-!
# Stage Triangles after Truncation

This leaf records that removing the first stage of a total finite Postnikov system shifts every
remaining stage-triangle index by one.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem.Total
