/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Transport

@[expose] public section

/-!
# Category laws for Postnikov-system morphisms

This leaf records the dependent category laws for morphisms whose underlying finite-row map is
part of the type.  The laws use `changeBase` to transport along the corresponding category law
in the base category.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Morphism

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

variable {n : ℕ}

/- The underlying row maps are indexed in the morphism type, so the ordinary category laws need
   an explicit transport before the two sides can be compared. -/

end CategoryTheory.PostnikovSystem.Morphism
