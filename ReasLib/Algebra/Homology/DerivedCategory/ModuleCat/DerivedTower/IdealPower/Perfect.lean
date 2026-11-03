/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.IdealPower.Limit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Perfect
import ReasLib.Algebra.Category.CommRingCat.IdealPower.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect Limits of Ideal-Power Towers

This file gives the perfect analogue of the pseudo-coherent ideal-power limit API.  Generic
stagewise propagation lives in `DerivedTower.Perfect`; derived completeness remains independent
of perfectness in the sibling `Completeness` leaf.

@stack 09AW
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTower.Perfect

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace Limit

end Limit

end CategoryTheory.ModuleCat.IdealPowerTower.Perfect
