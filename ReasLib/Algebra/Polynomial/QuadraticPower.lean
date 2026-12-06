/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Algebra.Polynomial.IntCoefficients
import Mathlib.Tactic.Ring

/-!
# Powers of a quadratic with integer polynomial coefficients

Ascending lists of integer coefficient lists represent bivariate polynomials.
Repeated multiplication by a fixed quadratic computes its power while retaining
the padding of the coefficient lists.
-/

@[expose] public section

namespace Polynomial.Int

variable {R : Type*} [CommRing R]

/-- Evaluate the coefficients at `α` and the resulting row at `t`, both by Horner's rule. -/
def evalRow : List (List ℤ) → R → R → R
  | [], _, _ => 0
  | p :: r, α, t => horner α p + t * evalRow r α t

/-- Add two rows coefficientwise with zero padding, retaining the longer row's tail. -/
def addRows : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], s => s
  | p :: r, [] => p :: r
  | p :: r, q :: s => add p q :: addRows r s

/-- Multiply each coefficient of a row by a fixed integer polynomial, retaining padding. -/
def scaleRow (g : List ℤ) (r : List (List ℤ)) : List (List ℤ) := r.map (multiplyPadded g)

/-- Evaluation of the empty row is zero. -/
@[simp] lemma evalRow_nil (α t : R) : evalRow [] α t = 0 := rfl

/-- Evaluation adds the value of the head coefficient to `t` times the tail evaluation. -/
@[simp] lemma evalRow_cons (p : List ℤ) (r : List (List ℤ)) (α t : R) :
    evalRow (p :: r) α t = horner α p + t * evalRow r α t := rfl

/-- Evaluation preserves zero-padded row addition. -/
lemma evalRow_addRows (r s : List (List ℤ)) (α t : R) :
    evalRow (addRows r s) α t = evalRow r α t + evalRow s α t := by
  induction r generalizing s with
  | nil => simp [addRows]
  | cons p r ih =>
    cases s with
    | nil => simp [addRows]
    | cons q s =>
      simp only [addRows, evalRow_cons, horner_add, ih]
      ring

/-- Evaluation of a scaled row multiplies its value by the value of the scaling polynomial. -/
lemma evalRow_scaleRow (g : List ℤ) (r : List (List ℤ)) (α t : R) :
    evalRow (scaleRow g r) α t = horner α g * evalRow r α t := by
  induction r with
  | nil => simp [scaleRow]
  | cons p r ih =>
    simp only [scaleRow, List.map_cons, evalRow_cons, horner_multiplyPadded] at *
    rw [ih]
    ring

/-- Prepending an empty coefficient shifts the row by one degree, multiplying its value by `t`. -/
lemma evalRow_shift (r : List (List ℤ)) (α t : R) :
    evalRow (([] : List ℤ) :: r) α t = t * evalRow r α t := by
  simp

/-- One step of the quadratic recurrence multiplies a row by `g₀ + g₁ t + g₂ t²`. -/
def quadraticStep (g₀ g₁ g₂ : List ℤ) (r : List (List ℤ)) : List (List ℤ) :=
  addRows (scaleRow g₀ r) (addRows ([] :: scaleRow g₁ r) ([] :: [] :: scaleRow g₂ r))

/-- The coefficients in `t` of `(g₀ + g₁ t + g₂ t²) ^ k`, with each coefficient
itself an ascending list of integer coefficients. -/
def quadraticPower (g₀ g₁ g₂ : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k + 1 => quadraticStep g₀ g₁ g₂ (quadraticPower g₀ g₁ g₂ k)

/-- Evaluating the recursively computed row gives the corresponding power of the evaluated quadratic. -/
lemma evalRow_quadraticPower (g₀ g₁ g₂ : List ℤ) (k : ℕ) (α t : R) :
    evalRow (quadraticPower g₀ g₁ g₂ k) α t =
      (horner α g₀ + horner α g₁ * t + horner α g₂ * t ^ 2) ^ k := by
  induction k with
  | zero => simp [quadraticPower]
  | succ k ih =>
    simp only [quadraticPower, quadraticStep, evalRow_addRows, evalRow_scaleRow, evalRow_shift,
      ih, pow_succ]
    ring

end Polynomial.Int
