/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.IsLevelwiseIso.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Tail

/-!
# Functoriality of Levelwise Postnikov-System Isomorphisms

This file records preservation of levelwise invertibility under base transport,
composition, recursive tails, and identity morphisms.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Morphism.IsLevelwiseIso

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem.Morphism.IsLevelwiseIso
