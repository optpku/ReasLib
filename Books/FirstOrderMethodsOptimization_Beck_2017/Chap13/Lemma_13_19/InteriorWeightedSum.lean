import ReasLib.Analysis.Convex.FiniteCombination
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_18

-- Theorem-local interior-geometry helper for Lemma 13.19.

noncomputable section

open scoped BigOperators

namespace Lemma_13_19_InteriorWeights

/- Lemma 13.19: A strictly positive simplex-weighted combination belongs to the interior
of the vertex convex hull whenever that interior is nonempty. -/
#check (stdSimplex.sum_smul_mem_interior_convexHull_of_pos :
  ∀ {n l : ℕ} {a : Fin l → Fin n → ℝ} {w : Fin l → ℝ},
    (interior (convexHull ℝ (Set.range a))).Nonempty →
    w ∈ stdSimplex ℝ (Fin l) →
    (∀ j, 0 < w j) →
    (∑ j, w j • a j) ∈ interior (convexHull ℝ (Set.range a)))

/-- Helper for Lemma 13.19: a strictly positive simplex-weighted combination of the vertices lies
in the interior of the finite convex hull whenever that convex hull has nonempty interior. -/
theorem strictly_positive_stdSimplex_weighted_sum_mem_interior_convexHull
    {n l : ℕ} {a : Fin l → Fin n → ℝ} {w : Fin l → ℝ}
    (hΩ : (interior (convexHull ℝ (Set.range a))).Nonempty)
    (hw : w ∈ stdSimplex ℝ (Fin l))
    (hwPos : ∀ j, 0 < w j) :
    (∑ j, w j • a j) ∈ interior (convexHull ℝ (Set.range a)) := by
  exact stdSimplex.sum_smul_mem_interior_convexHull_of_pos hΩ hw hwPos

end Lemma_13_19_InteriorWeights
