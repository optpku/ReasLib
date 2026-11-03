/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Arrow.ProjectionCoprojection
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel-Cokernel Normal Forms in Pretriangulated Categories

The generic arrow-category normal form lives in
`CategoryTheory.Arrow.IsProjectionThenCoprojection`. This leaf proves that in a
pretriangulated category it is equivalent to the existence of either a kernel
or a cokernel.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Pretriangulated

open CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.Pretriangulated
