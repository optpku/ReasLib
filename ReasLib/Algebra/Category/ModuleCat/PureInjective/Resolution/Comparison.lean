/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat.PureInjectiveCoresolution

variable {A : Type u} [CommRing A]
variable {M N : ModuleCat.{v} A}

end ModuleCat.PureInjectiveCoresolution
