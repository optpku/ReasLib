/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.IntFamily
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Extension of Morphisms of Finite Postnikov Systems

The generic successor-diagonal shifted-Hom condition first transfers to the
auxiliary objects of a Postnikov system, then makes every finite-row morphism
lift to a Postnikov-system morphism.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

namespace PostnikovSystem

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

end

end PostnikovSystem

namespace PostnikovSystem.Morphism

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

end

end PostnikovSystem.Morphism

end CategoryTheory
