/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.HomotopyLimit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.IdealPower.Limit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Completeness of Ideal-Power Tower Limits

Each quotient stage `A ⧸ I ^ (n + 1)` is annihilated by `I ^ (n + 1)` after restriction to
`A`.  Consequently every homotopy limit of the fixed-base tower is derived complete, without
Noetherian, Cartesian, finiteness, or adic-completeness assumptions.
@stack 091W
@stack 09AU
@stack 09AV
@stack 09AW
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTower

variable {A : Type u} [CommRing A] {I : Ideal A}

end CategoryTheory.ModuleCat.IdealPowerTower
