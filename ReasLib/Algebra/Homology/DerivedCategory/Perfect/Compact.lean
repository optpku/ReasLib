/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact Objects in Derived Categories of Modules

@stack 07LT

This leaf owns the intrinsic identification of perfect complexes with compact objects.  Keeping
the comparison beside `DerivedCategory.IsPerfect` lets downstream Morita and duality APIs use
either formulation without importing a textbook chapter.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R]

end DerivedCategory
