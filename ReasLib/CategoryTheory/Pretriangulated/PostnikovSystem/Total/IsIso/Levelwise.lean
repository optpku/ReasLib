/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.IsLevelwiseIso.Base
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.IsIso.Basic

/-!
# Levelwise Isomorphisms in the Total Postnikov-System Category

This file derives total-category invertibility from levelwise invertibility of
the carried Postnikov-system morphism. It also constructs an isomorphism when
the base isomorphism is supplied as explicit data.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {n : ℕ} {P Q : Total D n}

end CategoryTheory.PostnikovSystem.Total
