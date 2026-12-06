/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Quartic

/-!
# Directed root excess of complex quartics

This module records the sharp bound on the directed excess from the zeros of a
complex quartic in the closed unit disk to those of its second derivative, along
with the equality criterion.
-/

@[expose] public section

open Polynomial

/- sendov | Sendov.Section4 | HigherDerivativeSendov_2026.Sendov.Section4.PolynomialEquality
Theorem B (bound). For a complex quartic with all zeros in the closed unit disk,
the directed distance from its zeros to those of its second ordinary derivative is at most
`2 / Real.sqrt 3`. -/
#check (_root_.Polynomial.rootExcess_le_two_div_sqrt_three :
  ∀ (f : ℂ[X]), f.natDegree = 4 →
    f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) ≤
      2 / Real.sqrt 3)

/- Theorem B (equality). A complex quartic with all zeros in the closed unit disk attains
directed distance `2 / Real.sqrt 3` to the zeros of its second ordinary derivative
exactly when it is a nonzero scalar multiple of a rotation of the extremal polynomial. -/
#check (_root_.Polynomial.rootExcess_eq_two_div_sqrt_three_iff :
  ∀ (f : ℂ[X]), f.natDegree = 4 →
    f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    (Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) =
      2 / Real.sqrt 3 ↔
    ∃ (c : ℂ) (θ : ℝ), c ≠ 0 ∧
      f = C c * (X - C (Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 *
        (X ^ 2 + C (((2 : ℂ) / 3) * Complex.exp (Complex.I * (θ : ℂ))) * X +
          C (Complex.exp (2 * Complex.I * (θ : ℂ))))))
