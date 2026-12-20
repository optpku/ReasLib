/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Algebra.Polynomial.QuadraticPower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interval moments of integer polynomial rows

Integrating a row against a natural power of the integration variable amounts
to dividing its evaluated coefficients by shifted positive integers. The
quadratic power recurrence then computes moments of a scaled real quadratic.
-/

@[expose] public section

namespace Polynomial.Int

open MeasureTheory

/-- Sum the evaluated coefficients of a row, dividing coefficient `j` by `i + j + 4`.
This is the integral of the evaluated row against `t ^ (i + 3)` on `[0, 1]`. -/
noncomputable def weightedRow : List (List ℤ) → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | p :: r, i, α => horner α p / ((i : ℝ) + 4) + weightedRow r (i + 1) α

/-- At a fixed real coefficient parameter, row evaluation is continuous in the outer variable. -/
lemma continuous_evalRow (r : List (List ℤ)) (α : ℝ) :
    Continuous fun t : ℝ => evalRow r α t := by
  induction r with
  | nil => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | cons p r ih =>
    simp only [evalRow_cons]
    exact continuous_const.add (continuous_id.mul ih)

/-- The interval integral of a row evaluated at `α` and weighted by `t ^ (i + 3)`
from zero to one is its recursively weighted coefficient sum. -/
lemma integral_weightedRow (r : List (List ℤ)) (i : ℕ) (α : ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (i + 3) * evalRow r α t) = weightedRow r i α := by
  induction r generalizing i with
  | nil => simp [weightedRow]
  | cons p r ih =>
    have hfun : (fun t : ℝ => t ^ (i + 3) * evalRow (p :: r) α t)
        = fun t : ℝ => horner α p * t ^ (i + 3) + t ^ (i + 1 + 3) * evalRow r α t := by
      funext t
      simp only [evalRow_cons]
      ring
    have h1 : IntervalIntegrable (fun t : ℝ => horner α p * t ^ (i + 3)) volume 0 1 :=
      (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ (i + 1 + 3) * evalRow r α t) volume 0 1 :=
      ((continuous_pow _).mul (continuous_evalRow r α)).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      integral_pow, ih]
    simp only [weightedRow]
    push_cast
    ring

/-- If `D ≠ 0` and `D * f` is pointwise the quadratic with coefficient lists
`g₀`, `g₁` and `g₂` evaluated at `α`, the moment of `f ^ k` against
`t ^ (i + 3)` on `[0, 1]` is the weighted quadratic power row divided by `D ^ k`. -/
theorem integral_scaledQuadraticPower (f : ℝ → ℝ) (i k : ℕ) {α D : ℝ}
    {g₀ g₁ g₂ : List ℤ} (hD : D ≠ 0)
    (hf : ∀ t : ℝ, D * f t = horner α g₀ + horner α g₁ * t + horner α g₂ * t ^ 2) :
    (∫ t in (0 : ℝ)..1, t ^ (i + 3) * f t ^ k) =
      weightedRow (quadraticPower g₀ g₁ g₂ k) i α / D ^ k := by
  have hpow (t : ℝ) : t ^ (i + 3) * f t ^ k =
      (t ^ (i + 3) * evalRow (quadraticPower g₀ g₁ g₂ k) α t) / D ^ k := by
    rw [evalRow_quadraticPower, ← hf t, mul_pow]
    apply (eq_div_iff (pow_ne_zero k hD)).2
    ring
  simp only [hpow]
  rw [intervalIntegral.integral_div, integral_weightedRow]

end Polynomial.Int
