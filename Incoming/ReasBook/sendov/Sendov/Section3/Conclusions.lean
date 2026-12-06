/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Polynomial.WeightedDerivative

/-!
# Weighted derivative root bound

This module records Theorem 1.2, which bounds the distance from a point in the
closed unit disk to a root of the weighted derivative.
-/

@[expose] public section

open Polynomial

/- sendov | Sendov.Section3 | HigherDerivativeSendov_2026.Sendov.Section3.Conclusions
Theorem 1.2. If `s ≥ 2` and `g` has positive degree `r` with all its zeros in
the closed unit disk, then for every `a` in that disk the polynomial
`(X - C a) * derivative g + C (s : ℂ) * g` has a zero `ζ` satisfying
`‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1)`. -/
#check (_root_.Polynomial.existsRootNearDerivativeCombination :
    ∀ (s r : ℕ) (g : ℂ[X]) (a : ℂ),
      2 ≤ s → 0 < r → g.natDegree = r →
      g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 → ‖a‖ ≤ 1 →
      ∃ ζ : ℂ, ((X - C a) * derivative g + C (s : ℂ) * g).IsRoot ζ ∧
        ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1))
