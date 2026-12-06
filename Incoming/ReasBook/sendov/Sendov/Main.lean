/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Polynomial.HigherDerivativeSendov

/-!
# Higher-derivative Sendov bounds

This module records the pointwise distance bound and the directed excess bound
for the roots of iterated derivatives of complex polynomials with zeros in the
closed unit disk.
-/

open Polynomial

/- sendov | Sendov.Main | HigherDerivativeSendov_2026.Sendov.Main
Theorem A: For a complex polynomial of degree at least two whose zeros lie in the
closed unit disk, the directed distance from its distinct zeros to those of its `s`-fold
ordinary derivative is at most `2 * s / (s + 1)` for `1 ≤ s < p.natDegree`. -/
#check (_root_.Polynomial.rootExcess_le : ∀ (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree),
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1))

/- Every prescribed root has a root of the `s`-fold ordinary derivative within
distance `2 * s / (s + 1)` under the unit-disk and degree hypotheses. -/
#check (_root_.Polynomial.existsRootNearIterateDerivative : ∀ (p : ℂ[X]) (s : ℕ)
    (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) (a : ℂ) (ha : p.IsRoot a),
    ∃ ζ : ℂ, (derivative^[s] p).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1))
