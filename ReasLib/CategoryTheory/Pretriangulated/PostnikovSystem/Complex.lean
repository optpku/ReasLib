/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.Complex
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Factorization

/-!
# Underlying Complexes of Postnikov Systems

Every finite Postnikov system canonically witnesses that its underlying composable row has
square-zero consecutive maps.  This is the general owner of that fact; constructions of
particular Postnikov systems should use it instead of reproving complexness.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem
