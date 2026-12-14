/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.Data.Int.Interval
public import ReasLib.CategoryTheory.Filtration.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Interval-Split Filtered Objects

This module defines the finite filtered object obtained from a finite direct sum indexed by an
integer interval.  Its filtration at `p` is the direct sum of the summands whose indices are at
least `p`.  Computational lemmas for this construction live in `IntervalSplit.Computation`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [HasFiniteBiproducts C]
variable (a b : ℤ) (J : Set.Icc a b → C)

namespace IntervalTail

namespace IsoBiproduct

end IsoBiproduct

namespace OfLE

end OfLE

namespace Filtration

end Filtration

namespace Subobject

end Subobject
end IntervalTail

namespace IntervalSplit

namespace Stage

end Stage
end IntervalSplit

end CategoryTheory.DecreasingFilteredObject
