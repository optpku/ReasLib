/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction.Relative
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relatively flat finitely presented quotients

This leaf owns the object properties selecting finitely presented, relatively flat quotient
modules on the two sides of a `FiberProductBaseChangeSituation`.

@stack 08KR
-/

open CategoryTheory

universe u

namespace FiberProductBaseChangeSituation

variable {B A A' Dp : Type u}
variable [CommRing B] [CommRing A] [CommRing A'] [CommRing Dp]

local notation "Situation" => @FiberProductBaseChangeSituation B A A' Dp _ _ _ _

/-- The property of a `D'`-module being finitely presented over `D'` and flat over `B'`. -/
@[stacks 08KR "finitely presented relative-flat modules"]
abbrev relativeFpFlatModuleProperty (S : Situation) : ObjectProperty (ModuleCat Dp) :=
  fun Q ↦ Module.FinitePresentation Dp Q ∧ RelativeFlat.moduleProperty S Q

/-- Remark 15.7.8 (1): surjective quotients of `L'` with finitely presented relatively flat
targets. -/
@[stacks 08KR "Remark 15.7.8 (1)"]
abbrev relativeFpFlatQuotientProperty
    (S : Situation) (L' : ModuleCat Dp) : ObjectProperty (Under L') :=
  fun Q ↦ Function.Surjective Q.hom.hom ∧ relativeFpFlatModuleProperty S Q.right

namespace RelativeFpFlatQuotient

end RelativeFpFlatQuotient

end FiberProductBaseChangeSituation

end
