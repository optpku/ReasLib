/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Polynomial.HigherDerivativeSendov

/-!
# Convex hull of higher-derivative zeros

The convex-hull corollary of the higher-derivative Sendov bound controls the
directed distance from the original zeros to the hull of the derivative zeros.
-/

open Polynomial

/- sendov | Sendov.ConvexHull | HigherDerivativeSendov_2026.Sendov.ConvexHull
Corollary 1.3. Under the hypotheses of Theorem A, the directed distance from
the distinct zeros of `p` to the real convex hull of the distinct zeros of its
`s`-fold ordinary derivative is at most `2 * s / (s + 1)` for `1 ≤ s < p.natDegree`. -/
#check (_root_.Polynomial.rootConvexHullExcess_le :
    ∀ (p : ℂ[X]) (s : ℕ),
      2 ≤ p.natDegree →
      p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
      1 ≤ s → s < p.natDegree →
      Metric.excess (p.rootSet ℂ) (convexHull ℝ ((derivative^[s] p).rootSet ℂ)) ≤
        2 * (s : ℝ) / ((s : ℝ) + 1))
