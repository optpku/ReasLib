import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_19.SimplexWeights
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap13.Lemma_13_16
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.OrderClosed
import ReasLib.Analysis.Convex.StdSimplexRecursion
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open Filter
open scoped BigOperators Topology

section

variable {l : ℕ}
variable {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : stdSimplex ℝ (Fin l)}

/- Helper for Lemma 13.19: the generic barycentric recursion
`v^{k+1} = (1 - λ_k) v^k + λ_k e_{i_k}` on the standard simplex. -/
local notation "w[" k "]" =>
  simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k

/- Helper for Lemma 13.19: the generic simplex-weight recursion preserves membership in the
standard simplex under `0 ≤ λ_k ≤ 1`. -/
lemma source0_simplex_vertex_weight_recursion_mem_stdSimplex
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k, w[k] ∈ stdSimplex ℝ (Fin l)
  | 0 => by
      -- The recursion starts from the initial simplex point.
      change (v0 : Fin l → ℝ) ∈ stdSimplex ℝ (Fin l)
      exact v0.property
  | k + 1 => by
      have hk := source0_simplex_vertex_weight_recursion_mem_stdSimplex h_nonneg h_le_one k
      refine ⟨?_, ?_⟩
      · -- Each coordinate stays nonnegative because the update is a convex combination of
        -- nonnegative coordinates and the chosen simplex vertex.
        intro j
        have hindicator_nonneg : 0 ≤ if j = i k then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hw_nonneg : 0 ≤ w[k] j := hk.1 j
        simpa [simplex_vertex_weight_recursion] using
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (h_le_one k)) hw_nonneg)
            (mul_nonneg (h_nonneg k) hindicator_nonneg)
      · -- The updated coordinates still sum to one because the coefficients form a convex
        -- combination of the previous simplex point and the selected simplex vertex.
        have hindicator_sum :
            (∑ j : Fin l, (if j = i k then (1 : ℝ) else 0)) = 1 := by
          simp
        calc
          ∑ j : Fin l, w[k + 1] j
              = ∑ j : Fin l, ((1 - lam k) * w[k] j + lam k * if j = i k then 1 else 0) := by
                  simp [simplex_vertex_weight_recursion]
          _ = ∑ j : Fin l, ((1 - lam k) * w[k] j) +
                ∑ j : Fin l, (lam k * if j = i k then 1 else 0) := by
                rw [Finset.sum_add_distrib]
          _ = (1 - lam k) * ∑ j : Fin l, w[k] j +
                lam k * ∑ j : Fin l, (if j = i k then 1 else 0) := by
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = (1 - lam k) * 1 + lam k * 1 := by
                rw [hk.2, hindicator_sum]
          _ = 1 := by
                ring

/- Helper for Lemma 13.19: every generic barycentric coordinate stays above the initial
coordinate times the complementary product `∏_{n<k} (1 - λ_n)`. -/
lemma source0_simplex_vertex_weight_recursion_prod_lower_bound
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k j, (∏ n ∈ Finset.range k, (1 - lam n)) * v0 j ≤ w[k] j
  | 0, j => by
      -- The empty product is `1`, so the recursion starts at equality.
      simp [simplex_vertex_weight_recursion]
  | k + 1, j => by
      have hk := source0_simplex_vertex_weight_recursion_prod_lower_bound h_nonneg h_le_one k j
      have hindicator_nonneg :
          0 ≤ lam k * if j = i k then (1 : ℝ) else 0 := by
        have : 0 ≤ if j = i k then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        exact mul_nonneg (h_nonneg k) this
      calc
        (∏ n ∈ Finset.range (k + 1), (1 - lam n)) * v0 j
            = ((∏ n ∈ Finset.range k, (1 - lam n)) * (1 - lam k)) * v0 j := by
                simp [Finset.prod_range_succ]
        _ = (1 - lam k) * ((∏ n ∈ Finset.range k, (1 - lam n)) * v0 j) := by
              ring
        _ ≤ (1 - lam k) * w[k] j := by
              exact mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (h_le_one k))
        _ ≤ (1 - lam k) * w[k] j + lam k * if j = i k then 1 else 0 := by
              exact le_add_of_nonneg_right hindicator_nonneg
        _ = w[k + 1] j := by
              simp [simplex_vertex_weight_recursion]

/- Helper for Lemma 13.19: if the generic stepsizes are summable and satisfy `0 ≤ λ_k < 1`,
then every barycentric coordinate stays uniformly above a positive multiple of its initial value. -/
end
