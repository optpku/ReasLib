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

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.MeasureTheory.Integral.PackedPolynomialMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the classical Sendov quadratic

Clearing the denominator of the normalized quadratic gives three integer
coefficient lists in the real parameter. A quadratic power recurrence computes
the weighted moments using these lists and the explicit degree-dependent scale.
-/

@[expose] public section

namespace Sendov.Classical

open Polynomial.Int

/-- If `D ≠ 0` and `D * Q n α t` is the quadratic with coefficient lists
`g₀`, `g₁` and `g₂` evaluated at `α` for every real `t`, the moment against
`t ^ 3` is the weighted recurrence row divided by `D ^ k`. -/
theorem integral_moment_rec {n k : ℕ} {α D : ℝ} {g₀ g₁ g₂ : List ℤ} (hD : D ≠ 0)
    (hQ : ∀ t : ℝ, D * Q n α t = horner α g₀ + horner α g₁ * t + horner α g₂ * t ^ 2) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k) =
      weightedRow (quadraticPower g₀ g₁ g₂ k) 0 α / D ^ k :=
  integral_scaledQuadraticPower (Q n α) 0 k hD hQ

/-- The constant coefficient `D = 2 * M n * (3 + α)` as an integer polynomial in `α`. -/
def gg0 (n : ℕ) : List ℤ := [6 * ((n : ℤ) - 1), 2 * ((n : ℤ) - 1)]

/-- The linear coefficient `-2 * D * c n α` of the cleared quadratic as an integer
polynomial in `α`, where `D = 2 * M n * (3 + α)`. -/
def gg1 (n : ℕ) : List ℤ := [-12 * ((n : ℤ) - 1), 12 - 2 * ((n : ℤ) - 1), 4]

/-- The quadratic coefficient `D * A n α` of the cleared quadratic as an integer
polynomial in `α`, where `D = 2 * M n * (3 + α)`. -/
def gg2 (n : ℕ) : List ℤ := [6 * ((n : ℤ) - 1), 2 * ((n : ℤ) - 1) - 12, -4]

/-- The constant coefficient polynomial has two entries. -/
@[simp] lemma gg0_length (n : ℕ) : (gg0 n).length = 2 := rfl

/-- The linear coefficient polynomial has three entries. -/
@[simp] lemma gg1_length (n : ℕ) : (gg1 n).length = 3 := rfl

/-- The quadratic coefficient polynomial has three entries. -/
@[simp] lemma gg2_length (n : ℕ) : (gg2 n).length = 3 := rfl

/-- For `2 ≤ n` and `0 ≤ α`, multiplying the normalized quadratic by
`2 * M n * (3 + α)` gives the quadratic whose coefficients are the evaluations
of `gg0 n`, `gg1 n` and `gg2 n` at `α`. -/
lemma DQ_eq (n : ℕ) (hn : 2 ≤ n) (α t : ℝ) (hα : 0 ≤ α) :
    (2 * M n * (3 + α)) * Q n α t
      = horner α (gg0 n) + horner α (gg1 n) * t + horner α (gg2 n) * t ^ 2 := by
  have hM : ((n : ℝ) - 1) ≠ 0 := by
    have h := M_pos hn
    simp only [M] at h
    linarith
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  simp only [gg0, gg1, gg2, horner_cons, horner_nil, Q, c, A, M]
  push_cast
  field_simp
  ring

/-- For `2 ≤ n` and `0 ≤ α`, the moment against `t ^ 3` is the weighted row
computed from the three degree-specific integer coefficient lists, divided by
the `k`-th power of `2 * M n * (3 + α)`. -/
theorem integral_moment_of (n k : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k)
      = weightedRow (quadraticPower (gg0 n) (gg1 n) (gg2 n) k) 0 α /
        (2 * M n * (3 + α)) ^ k := by
  have hM : 0 < M n := M_pos hn
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  exact integral_moment_rec (n := n) (k := k) (by positivity) (fun t => DQ_eq n hn α t hα)

/-- For `2 ≤ n` and `0 ≤ α`, a numerator with the same evaluation as the integer
weighted row gives the Sendov moment after division by `L * (2 * M n * (3 + α)) ^ k`,
where positive `L` clears every row denominator. -/
theorem integral_moment_packed (n k : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 ≤ α)
    (L : ℤ) (hL : 0 < L) (Nmom : List ℤ)
    (hdvd : ∀ j, j < 2 * k + 1 → ((0 : ℕ) + j + 4 : ℤ) ∣ L)
    (hNmom : horner α Nmom = horner α (wsum L 0 (quadraticPower (gg0 n) (gg1 n) (gg2 n) k))) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k)
      = horner α Nmom / ((L : ℝ) * (2 * M n * (3 + α)) ^ k) := by
  have hM : 0 < M n := M_pos hn
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hD : (0 : ℝ) < 2 * M n * (3 + α) := by positivity
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdvd' : ∀ j, j < (quadraticPower (gg0 n) (gg1 n) (gg2 n) k).length →
      ((0 : ℕ) + j + 4 : ℤ) ∣ L := by
    intro j hj
    rw [length_quadraticPower] at hj
    exact hdvd j hj
  have hw := horner_wsum L (quadraticPower (gg0 n) (gg1 n) (gg2 n) k) 0 α hdvd'
  rw [integral_moment_of n k hn α hα, hNmom, hw]
  field_simp

end Sendov.Classical
