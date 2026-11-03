/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Idempotents.Countable
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Idempotent Completeness of Pretriangulated Categories

In a pretriangulated category, split morphisms have the expected kernels and
cokernels. Combined with the generic countable criteria in
`CategoryTheory.Idempotents.Countable`, this yields idempotent completeness
from countable products or countable coproducts.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Pretriangulated

open CategoryTheory.Limits

end CategoryTheory.Pretriangulated
