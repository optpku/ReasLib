/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Category
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Limits of Divided Power Rings

A limiting cone of commutative rings carries divided powers on the intersection of the
inverse images of the diagram ideals. The divided power operations act coordinatewise.
This construction gives all small limits of divided power rings, and the forgetful functor
preserves limits.
-/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DividedPowerRing

namespace forgetCommRing

section

variable {J : Type v} [Category.{w} J] 

end

end forgetCommRing

end DividedPowerRing
