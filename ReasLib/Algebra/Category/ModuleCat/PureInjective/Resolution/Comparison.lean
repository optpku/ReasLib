/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution

/-!
# Imports for comparison of pure injective coresolutions

This module re-exports pure injective coresolutions of modules over a commutative ring
and the homotopy category of complexes. Together these imports provide universally
exact augmented cochain complexes with pure injective terms and a category in which
homotopic cochain maps agree.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat.PureInjectiveCoresolution

variable {A : Type u} [CommRing A]
variable {M N : ModuleCat.{v} A}

end ModuleCat.PureInjectiveCoresolution
