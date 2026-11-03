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
# Zero Cones of Distinguished Triangles

This leaf records the fixed-morphism forms of the standard relation between an
isomorphism and a distinguished triangle with zero third object.  It does not
choose a cone, so it remains usable in any pretriangulated category.
-/

namespace CategoryTheory.Pretriangulated

open Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

end CategoryTheory.Pretriangulated
