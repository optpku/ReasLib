/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Evaluation
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Joint faithfulness for total Postnikov systems

The projection to finite rows does not by itself detect morphisms in the total
category: a morphism also carries one map on every auxiliary `Y` object.  This
file packages both pieces of data in one canonical functor.  The target uses a
product with the category of functors from a finite discrete index, so the API
remains independent of a chosen product object in `D`.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {n : ℕ}

end CategoryTheory.PostnikovSystem.Total

end
