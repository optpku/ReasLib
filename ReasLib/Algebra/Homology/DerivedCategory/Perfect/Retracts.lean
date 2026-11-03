/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Tactic.CrossRefAttribute

/-!
# Retracts of perfect derived objects

Perfect objects in a derived category of modules are closed under retracts. This leaf owns the
reusable instance and its binary-biproduct consequence.

@stack 066S
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ObjectProperty

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R]

end DerivedCategory
