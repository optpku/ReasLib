/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/

module

public import ReasLib.Analysis.Polynomial.WeightedDerivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic

/-!
# Weighted derivative root bound

This module records the weighted derivative root bound from HigherDerivativeSendov_2026.
-/

open Polynomial

/- sendov | ReasLib.Analysis | HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.WeightedDerivative
**Theorem 1.2 (§3.3).**
If `s ≥ 2` and `g` has positive degree `r` with all its zeros in
the closed unit disk, then for every `a` in that disk the weighted derivative
`(X - C a) * derivative g + C (s : ℂ) * g` has a zero `ζ` satisfying
`‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1)`.

Lemma 3.6, specialized to integer exponents `p ≥ 3` and `0 ≤ B < A`.
The manuscript allows real exponents and includes `B = A`.

Positivity implication of Lemma A.1. Given a Bernstein expansion on `[L, U]` and
positive coefficients, the function is positive on that interval. Finite certificates supply
the expansions for the individual polynomials.

Source: HigherDerivativeSendov_2026, formalized by Chengliang Tan using Quokka.
-/
#check (_root_.Polynomial.existsRootNearDerivativeCombination :
    ∀ (s r : ℕ) (g : ℂ[X]) (a : ℂ),
      2 ≤ s → 0 < r → g.natDegree = r →
      g.rootSet ℂ ⊆ @Metric.closedBall ℂ
        (@SeminormedAddCommGroup.toPseudoMetricSpace ℂ
          (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ Complex.instNormedAddCommGroup))
        0 1 →
      ‖a‖ ≤ 1 →
      ∃ ζ : ℂ, ((X - C a) * derivative g + C (s : ℂ) * g).IsRoot ζ ∧
        ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1))
