/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.MeasureTheory.Function.LpDual
public import ReasLib.MeasureTheory.Function.LpBidual

/-!
# Integral duality and the weak bidual of real `Lp`

On a finite measure space, every bounded real-linear functional on `Lp` for
`1 < p < ∞` is integration against a function in the conjugate space.
Applying this duality in both exponent orders gives closed range for the
canonical weak-to-weak-star bidual map.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

#check (_root_.ContinuousLinearMap.surjective_mul_lpPairing_of_isFiniteMeasure :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hpq : p.toReal.HolderConjugate q.toReal),
    Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p))

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.LpDual -/
#check (_root_.MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hpq : p.toReal.HolderConjugate q.toReal),
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (Lp ℝ p μ))))

namespace VariationalRegularization.LpDual

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Two applications of finite-measure `Lp` duality fill the bidual. -/
theorem inclusionInDoubleDualWeak_range_isClosed (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (Lp ℝ p μ))) :=
  MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak μ p q hp hq hpq

end VariationalRegularization.LpDual
