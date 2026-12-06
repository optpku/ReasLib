/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Polynomial.HigherDerivativeSendov

/-!
# Higher-derivative Sendov bounds

The two source statements give the directed excess bound and its pointwise
version for the zeros of a complex polynomial in the closed unit disk.
-/

open Polynomial

/- sendov | ReasLib.Analysis | HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.Sendov
Theorem A.
For a complex polynomial of degree at least two whose zeros lie in the closed unit
disk, the directed distance from its distinct zeros to those of its `s`-fold ordinary
derivative is at most `2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
#check (_root_.Polynomial.rootExcess_le : ∀ (p : ℂ[X]) (s : ℕ),
    2 ≤ p.natDegree → p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    1 ≤ s → s < p.natDegree →
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1))

/- §2.1. Reduction of Theorem A.
Every prescribed root of a complex polynomial of degree at least two whose zeros lie
in the closed unit disk has a root of its `s`-fold ordinary derivative within distance
`2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
#check (_root_.Polynomial.existsRootNearIterateDerivative : ∀ (p : ℂ[X]) (s : ℕ),
    2 ≤ p.natDegree → p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    1 ≤ s → s < p.natDegree → ∀ (a : ℂ), p.IsRoot a →
    ∃ ζ : ℂ, (derivative^[s] p).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1))
