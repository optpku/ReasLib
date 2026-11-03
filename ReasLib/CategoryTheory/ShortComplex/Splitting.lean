/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Complementary maps in split short complexes

For an exact short complex in a balanced preadditive category, either half of a splitting
determines the other half uniquely.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ShortComplex.Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C]
variable {S : ShortComplex C}

end CategoryTheory.ShortComplex.Splitting

