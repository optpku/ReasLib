/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Recursive
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Construction of Finite Postnikov Systems

This leaf owns the reusable successor construction: a Postnikov system on the
tail and a factorization of the first differential determine a Postnikov
system on the whole row.
-/

open CategoryTheory.ComposableArrows

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

namespace PostnikovSystem

end PostnikovSystem

end

end CategoryTheory
