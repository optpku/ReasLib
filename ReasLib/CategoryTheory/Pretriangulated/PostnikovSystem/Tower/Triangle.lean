/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Basic

/-!
# Stage Triangles of Sequential Postnikov Towers

This leaf packages each stage of a sequential Postnikov tower as a triangle and
provides its projection, distinguishedness, and factorization API.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- Stacks 0D8Z: the distinguished triangle associated to a stage of a sequential Postnikov
tower. -/
@[stacks 0D8Z "stage triangle of a sequential Postnikov tower"]
def triangle (T : Tower D) (n : ℕ) : Triangle D :=
  Triangle.mk (T.toX (n + 1)) (T.toNext n) (T.connecting n)

end CategoryTheory.PostnikovSystem.Tower
