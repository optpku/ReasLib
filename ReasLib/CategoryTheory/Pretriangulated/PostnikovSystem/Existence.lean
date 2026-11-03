/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Extension
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.IsLevelwiseIso.Basic
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Existence and Isomorphism of Finite Postnikov Systems

This leaf applies the integer-indexed shifted-Hom vanishing condition to build
finite Postnikov systems and to compare two systems on the same finite row.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

namespace PostnikovSystem

namespace Existence

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

end

end Existence

end PostnikovSystem

namespace PostnikovSystem.Morphism

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

namespace Existence

end Existence

end

end PostnikovSystem.Morphism

end CategoryTheory
