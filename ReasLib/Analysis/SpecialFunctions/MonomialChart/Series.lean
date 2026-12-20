/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.MonomialChart
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series under monomial charts

A monomial chart on the closed unit cube pulls back a series with nonnegative real
exponents term by term. The coefficients stay fixed and the chart transforms the
exponent vectors. The corresponding terms agree, so the infinite sums agree and
absolute summability at an image polyradius transfers to the original polyradius.
-/

public section

namespace MonomialCubeChart

/-- Pulling back a mixed series on the cube amounts to
pulling back each generalized exponent. -/
lemma tsum_pullback_monomials {ι index : Type*} [Fintype ι]
    (chart : MonomialCubeChart ι) {x : ι → ℝ} (hx : x ∈ Set.Icc 0 1)
    (coeff : index → ℝ) (exponent : index → ι → ℝ) (he : ∀ n, 0 ≤ exponent n) :
    (∑' n, coeff n * ∏ k, chart.param x k ^ exponent n k) =
      ∑' n, coeff n * ∏ k, x k ^ chart.pullback (exponent n) k := by
  -- The ordinary factors are included in the coefficients and do not change.
  exact tsum_congr fun n ↦ congrArg (coeff n * ·) (chart.monomial hx (he n))

/-- Absolute summability at the image of a polyradius in
the cube implies absolute summability at that polyradius after pullback. -/
lemma summable_pullback_monomials {ι index : Type*} [Fintype ι]
    (chart : MonomialCubeChart ι) {radius : ι → ℝ} (hRadius : radius ∈ Set.Icc 0 1)
    (coeff : index → ℝ) (exponent : index → ι → ℝ) (he : ∀ n, 0 ≤ exponent n)
    (hSum : Summable fun n ↦ |coeff n| * ∏ k, chart.param radius k ^ exponent n k) :
    Summable fun n ↦ |coeff n| * ∏ k, radius k ^ chart.pullback (exponent n) k := by
  -- At this radius the weights of corresponding terms are equal.
  exact hSum.congr fun n ↦ congrArg (|coeff n| * ·) (chart.monomial hRadius (he n))

end MonomialCubeChart
