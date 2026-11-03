/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.IdealPower
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Limit.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presented Limits of Ideal-Power Derived Towers

This file specializes the generic presented-limit base-change construction to the canonical
quotients `A ⧸ I ^ (n + 1)`.  Its concrete object and map retain an explicit derived extension
model, while the generic owner remains visible underneath.
@stack 09AU
@stack 09AV
@stack 09AW
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTower.Limit

variable {A : Type u} [CommRing A] {I : Ideal A}

end CategoryTheory.ModuleCat.IdealPowerTower.Limit
