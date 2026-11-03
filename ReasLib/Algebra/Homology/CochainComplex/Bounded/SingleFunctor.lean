/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Single Objects in Bounded-Below Cochain Complexes

This file lifts the shift-compatible family of single-object cochain complexes to the
full subcategory of bounded-below complexes.  It also records the canonical comparisons
with the ambient cochain-complex and bounded-below homotopy-category models.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.Plus

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

section Homotopy

variable [HasBinaryBiproducts C]

end Homotopy

end CochainComplex.Plus
