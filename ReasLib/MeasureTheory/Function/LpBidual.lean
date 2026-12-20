/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.DoubleDual
public import Mathlib.MeasureTheory.Function.Holder
import ReasLib.MeasureTheory.Function.LpDual

/-!
# The weak-star bidual of real `Lp`

Surjectivity of the multiplication pairings for both orders of Hölder conjugate
exponents gives a closed-range criterion for the canonical weak bidual map.
For finite measures and finite exponents, integral duality supplies both surjections.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- The canonical weak-to-weak-star bidual map of real `Lp` at exponent `p` has closed
range if the multiplication pairings in both orders of the Hölder conjugate exponents
`p` and `q` represent every continuous linear functional on the paired spaces. -/
lemma isClosed_range_inclusionInDoubleDualWeak_of_pairingSurjective
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [q.HolderConjugate p]
    (hp : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q))
    (hq : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p)) :
    IsClosed (Set.range
      (NormedSpace.inclusionInDoubleDualWeak ℝ (MeasureTheory.Lp ℝ p μ))) := by
  apply NormedSpace.isClosed_range_inclusionInDoubleDualWeak_of_dualPair
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q)
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p) _ hp hq
  intro f g
  rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  funext x
  exact mul_comm _ _

/-- On a finite measure space with finite Hölder-conjugate exponents `p` and `q`,
the canonical weak-to-weak-star bidual map of real `Lp` at exponent `p` has closed
range by applying integral duality in both exponent orders. -/
theorem isClosed_range_inclusionInDoubleDualWeak
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (Lp ℝ p μ))) := by
  apply isClosed_range_inclusionInDoubleDualWeak_of_pairingSurjective μ p q
  · exact ContinuousLinearMap.surjective_mul_lpPairing_of_isFiniteMeasure μ q p hq hp hpq.symm
  · exact ContinuousLinearMap.surjective_mul_lpPairing_of_isFiniteMeasure μ p q hp hq hpq

end MeasureTheory.Lp
