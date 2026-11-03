/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Counterexamples
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Example 29.50.4: over an infinite field, the morphism from the affine line to the affine
thickening defined by `(x - α)y_α` and `y_αy_β` is birational. -/

#check
  (AlgebraicGeometry.BirationalCounterexample.OddLocalization.zero_not_mem :
    (0 : ℤ) ∉ AlgebraicGeometry.BirationalCounterexample.OddLocalization.submonoid)

