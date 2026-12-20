/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.CommRingCat.IdealPower
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedExtension.ConeModel
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Towers over Ideal-Power Quotients

This file specializes derived module towers to the canonical inverse system
`A ⧸ I ^ (n + 1)` and supplies the canonical fixed-base tower over `A`.
@stack 09AU
@stack 09AV
@stack 09AW
@stack 0CQF
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A]

/-- A compatible tower of derived modules over the quotients `A ⧸ I ^ (n + 1)`. -/
@[stacks 0CQF "derived module tower over ideal-power quotients"]
abbrev IdealPowerTower (I : Ideal A) :=
  DerivedTower (CommRingCat.IdealPower.Positive.system I)

namespace IdealPowerTower

end IdealPowerTower

end CategoryTheory.ModuleCat
