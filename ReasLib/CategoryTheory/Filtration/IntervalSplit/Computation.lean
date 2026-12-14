/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.IntervalSplit.Basic

/-!
# Computations for Interval-Split Filtered Objects

This module records the arrow and factorization formulas for the interval-tail filtration.  These
are the stable downstream interface for constructing filtered maps into interval-split objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [HasFiniteBiproducts C]
variable (a b : ℤ) (J : Set.Icc a b → C)

namespace IntervalSplit.Stage.Iso

end IntervalSplit.Stage.Iso

namespace IntervalTail.Subobject

end IntervalTail.Subobject

namespace IntervalSplit.Stage

end IntervalSplit.Stage

end CategoryTheory.DecreasingFilteredObject
