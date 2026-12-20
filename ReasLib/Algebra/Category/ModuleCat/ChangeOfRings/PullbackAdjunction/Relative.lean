/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction.Flat
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import ReasLib.RingTheory.Pullback.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative module pullbacks after ring base change

This leaf specializes the canonical module pullback adjunction to a fibre-product base-change
situation. It owns the source-specific counit, finite, flat, and finite-presentation interfaces;
the underlying right adjoint and adjunction remain the canonical `ModuleCat.Pullback` data.

@stack 08KM
@stack 08IH
@stack 07RW
@stack 08KP
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace FiberProductBaseChangeSituation

variable {B A A' Dp : Type u}
variable [CommRing B] [CommRing A] [CommRing A'] [CommRing Dp]

local notation "Situation" => @FiberProductBaseChangeSituation B A A' Dp _ _ _ _

namespace RelativeFlat

/-- The property of a `D'`-module being flat after restriction to the pullback base ring `B'`. -/
@[stacks 07RW "D'-modules flat over B'"]
def moduleProperty (S : Situation) : ObjectProperty (ModuleCat Dp) :=
  fun L ↦ Module.Flat S.Bprime ((ModuleCat.restrictScalars S.bprimeToDp).obj L)

/-- The full subcategory of `D'`-modules that are flat over `B'`. -/
@[stacks 07RW "category of D'-modules flat over B'"]
abbrev ModuleCategory (S : Situation) := (moduleProperty S).FullSubcategory

end RelativeFlat

end FiberProductBaseChangeSituation
