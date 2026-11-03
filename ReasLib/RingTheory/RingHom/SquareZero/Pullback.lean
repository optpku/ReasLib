/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import ReasLib.RingTheory.RingHom.SquareZero.Presentation

/-!
# Pullback of a square-zero A-algebra extension along a base map

Given 0 → N → C' → C → 0 and A → B → C, the base pullback constructs
B'_2 = C' ×_C B as a square-zero A-algebra extension of B by N.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom.SquareZeroExtension

variable {A C N : Type u}
variable [CommRing A] [CommRing C] [Algebra A C]
variable [AddCommGroup N] [Module C N] [Module A N] [IsScalarTower A C N]

end SquareZeroExtension

end RingHom
