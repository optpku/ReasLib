/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Existence
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.IsIso.Levelwise

@[expose] public section

/-!
# Isomorphism Consequences of Postnikov-System Existence

This leaf promotes a levelwise-isomorphic comparison on a fixed finite row to
an isomorphism in the total category of finite Postnikov systems.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Total.Existence

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem.Total.Existence
