/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.L2Space
public import ReasLib.Analysis.InnerProductSpace.StrongDual
public import ReasLib.MeasureTheory.Function.L2Dual

/-!
# Hilbert and real L² bidual evaluation

In spatial dimension two the critical exponent is two. The real L² case uses
the closed range of the weak-to-weak-star bidual map for real Hilbert spaces.
-/

public section

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.HilbertBidual
The canonical continuous bidual map of a real Hilbert space is surjective.
-/
#check (_root_.InnerProductSpace.surjective_inclusionInDoubleDual :
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))

#check (_root_.InnerProductSpace.isClosed_range_inclusionInDoubleDualWeak :
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E)))

#check (_root_.MeasureTheory.L2.isClosed_range_inclusionInDoubleDualWeak :
  ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α),
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (MeasureTheory.Lp ℝ 2 μ))))

#check (_root_.MeasureTheory.L2.isClosed_range_inclusionInDoubleDualWeak_of_eq_two :
  ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p = 2),
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (MeasureTheory.Lp ℝ p μ))))
