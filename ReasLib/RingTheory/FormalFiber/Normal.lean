/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Normal.Ring

@[expose] public section

/-!
# Normal Formal Fibers

@stack 0C23

This file gives ordinary normality as a field-algebra property and records the completion theorem
in terms of that reusable formal-fiber predicate.
-/

open IsLocalRing

universe u v

namespace FieldAlgebraProperty

/-- Ordinary normality, viewed as a property of algebras over fields. -/
@[stacks 0C23 "normal field-algebra property"]
abbrev normal : FieldAlgebraProperty.{u, v} :=
  fun k A ↦ fun [Field k] [CommRing A] [Algebra k A] ↦ IsNormalRing A

end FieldAlgebraProperty

namespace IsNormalRing

end IsNormalRing
