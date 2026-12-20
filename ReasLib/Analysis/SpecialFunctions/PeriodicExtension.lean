/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- Two `1`-periodic scalar functions that agree on `[0, 1]` agree
everywhere on `ℝ`. -/
theorem eq_of_eqOn_unitInterval_of_onePeriodic
    {φ ψ : ℝ → ℝ}
    (hφ : Function.Periodic φ 1)
    (hψ : Function.Periodic ψ 1)
    (heq : Set.EqOn φ ψ (Set.Icc (0 : ℝ) 1)) :
    φ = ψ := by
  -- Reduce every real input to its fractional part, where both functions can be compared inside
  -- the fundamental domain `[0, 1]`.
  ext x
  have hfract_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Int.fract_nonneg x
    · exact le_of_lt (Int.fract_lt_one x)
  have hφ_shift : φ x = φ (Int.fract x) := by
    calc
      φ x = φ (Int.fract x + (Int.floor x : ℝ)) := by rw [Int.fract_add_floor]
      _ = φ (Int.fract x) := by
        simpa using (hφ.int_mul (Int.floor x) (Int.fract x))
  have hψ_shift : ψ x = ψ (Int.fract x) := by
    calc
      ψ x = ψ (Int.fract x + (Int.floor x : ℝ)) := by rw [Int.fract_add_floor]
      _ = ψ (Int.fract x) := by
        simpa using (hψ.int_mul (Int.floor x) (Int.fract x))
  calc
    φ x = φ (Int.fract x) := hφ_shift
    _ = ψ (Int.fract x) := heq hfract_mem
    _ = ψ x := hψ_shift.symm

/-- An affine formula on
`[a + 1, b + 1]` for a `1`-periodic function pulls back to `[a, b]`. -/
theorem Function.Periodic.eqOn_affine_of_unitTranslate
    {φ : ℝ → ℝ} (hperiodic : Function.Periodic φ 1)
    {a b sigma d : ℝ}
    (hshift : Set.EqOn φ (fun x ↦ sigma * x + d) (Set.Icc (a + 1) (b + 1))) :
    Set.EqOn φ (fun x ↦ sigma * x + (sigma + d)) (Set.Icc a b) := by
  intro x hx
  have hx_shift : x + 1 ∈ Set.Icc (a + 1) (b + 1) := by
    constructor <;> linarith [hx.1, hx.2]
  -- Compare the base point with its unit translate before rewriting the translated affine model.
  calc
    φ x = φ (x + 1) := by
      simpa using (hperiodic x).symm
    _ = sigma * (x + 1) + d := hshift hx_shift
    _ = sigma * x + (sigma + d) := by ring
