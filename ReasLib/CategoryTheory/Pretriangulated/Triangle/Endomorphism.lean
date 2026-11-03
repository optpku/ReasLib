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
# Endomorphisms of Distinguished Triangles

This leaf contains the idempotent-lifting calculus for an individual
distinguished triangle.  It is independent of any choice of an
idempotent-completion construction.
-/

namespace CategoryTheory.Pretriangulated.Triangle.Endomorphism

universe v u

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.Pretriangulated.Triangle.Endomorphism
