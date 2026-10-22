import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_19.InteriorWeightedSum
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_18
import ReasLib.Analysis.Convex.FiniteCombination
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_68d847f4808a2d4c444ccf4d




                                                          

noncomputable section

open Matrix
open scoped BigOperators

namespace Lemma_13_19_InteriorWeights

                                                                                                 
                                                                                             

theorem recovered_0
    {n l : ℕ} {a : Fin l → Fin n → ℝ} {w : Fin l → ℝ}
    (hΩ : (interior (convexHull ℝ (Set.range a))).Nonempty)
    (hw : w ∈ stdSimplex ℝ (Fin l))
    (hwPos : ∀ j, 0 < w j) :
    (∑ j, w j • a j) ∈ interior (convexHull ℝ (Set.range a)) := by
  first
  | exact _root_.Lemma_13_19_InteriorWeights.strictly_positive_stdSimplex_weighted_sum_mem_interior_convexHull
  | exact _root_.Lemma_13_19_InteriorWeights.strictly_positive_stdSimplex_weighted_sum_mem_interior_convexHull (n := n) (l := l) (a := a) (w := w) (hΩ := hΩ) (hw := hw) (hwPos := hwPos)
  | solve | apply _root_.Lemma_13_19_InteriorWeights.strictly_positive_stdSimplex_weighted_sum_mem_interior_convexHull <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_InteriorWeights.strictly_positive_stdSimplex_weighted_sum_mem_interior_convexHull <;> assumption

#print axioms Lemma_13_19_InteriorWeights.recovered_0
end Lemma_13_19_InteriorWeights


end


end Recovery_F_68d847f4808a2d4c444ccf4d
