/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpBidual

/-!
# Reflexivity from two dual representations

Hölder's inequality constructs maps from conjugate `Lp` spaces to their
continuous duals. The results below give the bidual consequence when both
pairings are surjective. The finite-measure dual representations are supplied
by `LpDual.lean`.
-/

public section

universe u v

#check (_root_.NormedSpace.inclusionInDoubleDual_surjective_of_dualPair :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] StrongDual ℝ F) (Q : F →L[ℝ] StrongDual ℝ E)
    (hflip : ∀ x y, P x y = Q y x)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q),
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))

#check (_root_.NormedSpace.isClosed_range_inclusionInDoubleDualWeak_of_dualPair :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] StrongDual ℝ F) (Q : F →L[ℝ] StrongDual ℝ E)
    (hflip : ∀ x y, P x y = Q y x)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q),
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E)))

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.DualPairBidual -/
#check (_root_.MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak_of_pairingSurjective :
  ∀ {α : Type u} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [q.HolderConjugate p]
    (hp : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q))
    (hq : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p)),
    IsClosed (Set.range
      (NormedSpace.inclusionInDoubleDualWeak ℝ (MeasureTheory.Lp ℝ p μ))))

namespace VariationalRegularization.BVCompactness

/-- The canonical weak-to-weak-star bidual map of real `Lp` at exponent `p` has closed
range if the multiplication pairings in both orders of the Hölder conjugate exponents
`p` and `q` represent every continuous linear functional on the paired spaces. -/
lemma lp_inclusionInDoubleDualWeak_range_isClosed_of_pairingSurjective
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [q.HolderConjugate p]
    (hp : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q))
    (hq : Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p)) :
    IsClosed (Set.range
      (NormedSpace.inclusionInDoubleDualWeak ℝ (MeasureTheory.Lp ℝ p μ))) :=
  MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak_of_pairingSurjective μ p q hp hq

end VariationalRegularization.BVCompactness
