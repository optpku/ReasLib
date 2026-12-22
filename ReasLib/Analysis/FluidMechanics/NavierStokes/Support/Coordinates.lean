/-
Source: https://github.com/openai/math
Adapted from openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
Sources under lean/OAI/
* Analysis/BoxTransport/Definitions.lean
* Analysis/PeriodicLattice/Basic.lean
* MathematicalPhysics/AlternatingFlow/Names.lean
* MathematicalPhysics/NavierStokes/BalancedTransport/ElementaryMotion.lean
* MathematicalPhysics/NavierStokes/BalancedTransport/ElementaryRouting.lean
* MathematicalPhysics/NavierStokes/BalancedTransport/ElementaryTemplate.lean
* MathematicalPhysics/NavierStokes/BalancedTransport/Model.lean
* MathematicalPhysics/NavierStokes/ForcedComputation/Flow/PlanarInitialShift.lean
* MathematicalPhysics/NavierStokes/ForcedComputation/Flow/PlanarTranslation.lean
* MathematicalPhysics/NavierStokes/ShearFlows/EffectiveInterface.lean
* MathematicalPhysics/NavierStokes/ShearFlows/Model.lean
* MathematicalPhysics/NavierStokes/VelocityDetection/RationalEvaluation.lean
* MathematicalPhysics/SheetFlows/FormulaProfiles.lean
* MathematicalPhysics/SheetFlows/Model.lean
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Coordinates and rational data for the flow models

The transport and lattice constructions specify points using exact rationals.
The planar recorder and shear flows take values in the same real coordinate
plane. Both evaluation schemes use an error tolerance of `2⁻ⁿ`.
-/

public section

namespace OAI

open Filter
open scoped Topology

/-- The coordinate plane with the product norm. -/
abbrev Plane := Fin 2 → ℝ

/-- An exact rational three-vector. -/
abbrev RationalVector3 := Fin 3 → ℚ

/-- Rational time followed by three rational spatial coordinates. -/
abbrev RationalSpaceTime := ℚ × RationalVector3

/-- A rational shift of the coordinate plane. -/
@[expose] def translatedPoint (δ : Fin 2 → ℚ) (x : Plane) : Plane :=
  fun j => x j + (δ j : ℝ)

/-- The tolerance requested at precision `n`. -/
@[expose] def dyadicTolerance (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

theorem tendsto_dyadicTolerance : Tendsto (fun n => (dyadicTolerance n : ℝ)) atTop (𝓝 0) := by
  simpa only [dyadicTolerance, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))

/-- A real parameter given by an exact rational constant. -/
@[expose] def RationalParameter (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace RationalParameter

theorem rat (q : ℚ) : RationalParameter (q : ℝ) := ⟨q, rfl⟩

theorem ofNat (n : ℕ) : RationalParameter (n : ℝ) := ⟨n, by simp⟩

theorem zero : RationalParameter 0 := by simpa using rat 0

theorem one : RationalParameter 1 := by simpa using rat 1

variable {x y : ℝ}

theorem add (hx : RationalParameter x) (hy : RationalParameter y) : RationalParameter (x + y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q + r, by simp⟩

theorem neg (hx : RationalParameter x) : RationalParameter (-x) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨-q, by simp⟩

theorem sub (hx : RationalParameter x) (hy : RationalParameter y) : RationalParameter (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul (hx : RationalParameter x) (hy : RationalParameter y) : RationalParameter (x * y) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  exact ⟨q * r, by simp⟩

theorem inv (hx : RationalParameter x) : RationalParameter x⁻¹ := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q⁻¹, by simp⟩

theorem div (hx : RationalParameter x) (hy : RationalParameter y) : RationalParameter (x / y) := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv

theorem pow (hx : RationalParameter x) (n : ℕ) : RationalParameter (x ^ n) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q ^ n, by simp⟩

theorem max (hx : RationalParameter x) (hy : RationalParameter y) : RationalParameter (max x y) := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

end RationalParameter

end OAI
