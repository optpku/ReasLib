/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Stage.Triangle
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Functor.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Stage.Triangle

/-!
# Evaluation of Finite Restrictions of Postnikov Towers

This leaf compares evaluation after finite restriction with the corresponding
row, auxiliary-object, and triangle evaluation functors on sequential towers.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem.Tower
