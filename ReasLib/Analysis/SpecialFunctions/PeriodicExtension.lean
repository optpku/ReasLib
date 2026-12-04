/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Defs

/-!
# Extensions of period one

`onePeriodicExtension` composes a function with the fractional-part map, giving
a function of period one that agrees with the original on `[0, 1)`. Two real
functions of period one agree everywhere if they agree on `[0, 1]`. An affine
formula for a periodic function on an interval translated by one can also be
pulled back to the original interval by adjusting the intercept.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming*, Sections 6.3.1 and 6.5.
-/

@[expose] public section

/-- Extend a function on the fundamental interval `[0, 1)` to a `1`-periodic
function by precomposing it with the fractional-part map. -/
noncomputable def onePeriodicExtension {R β : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (φ : R → β) : R → β :=
  φ ∘ Int.fract

/-- Unfolding formula for `onePeriodicExtension`. -/
@[simp] theorem onePeriodicExtension_apply {R β : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (φ : R → β) (r : R) :
    onePeriodicExtension φ r = φ (Int.fract r) :=
  rfl

/-- On the fundamental interval `[0, 1)`, `onePeriodicExtension φ` agrees with `φ`. -/
theorem onePeriodicExtension_eq_on_Ico {R β : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (φ : R → β) {u : R}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    onePeriodicExtension φ u = φ u := by
  simp [Int.fract_eq_self.2 ⟨hu0, hu1⟩]

/-- The function `onePeriodicExtension φ` has period `1`. -/
theorem onePeriodicExtension_periodic {R β : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (φ : R → β) :
    Function.Periodic (onePeriodicExtension φ) 1 :=
  (Int.fract_periodic R).comp φ
