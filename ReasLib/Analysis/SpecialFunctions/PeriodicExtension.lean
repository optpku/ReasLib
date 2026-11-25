module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Defs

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
