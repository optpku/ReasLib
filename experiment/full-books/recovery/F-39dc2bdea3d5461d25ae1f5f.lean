import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_19.SimplexWeights
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_39dc2bdea3d5461d25ae1f5f




-- Theorem-local helpers for Lemma 13.19.

noncomputable section

open Filter
open scoped BigOperators Topology

section

variable {l : ℕ}
variable {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : stdSimplex ℝ (Fin l)}

/-  Helper for Lemma 13.19: the generic barycentric recursion
`v^{k+1} = (1 - λ_k) v^k + λ_k e_{i_k}` on the standard simplex. -/

def recovered_0
    (lam : ℕ → ℝ) (i : ℕ → Fin l) (w0 : Fin l → ℝ) : ℕ → Fin l → ℝ :=
  Nat.rec w0 fun k wk j ↦
    (1 - lam k) * wk j + lam k * if j = i k then 1 else 0


example : @recovered_0 = @_root_.simplex_vertex_weight_recursion := rfl
#print axioms recovered_0
local notation "w[" k "]" =>
  simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k

/-  Helper for Lemma 13.19: the generic simplex-weight recursion preserves membership in the
standard simplex under `0 ≤ λ_k ≤ 1`. -/

lemma recovered_1
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k, w[k] ∈ stdSimplex ℝ (Fin l)
  := by
  first
  | exact _root_.simplex_vertex_weight_recursion_mem_stdSimplex
  | exact _root_.simplex_vertex_weight_recursion_mem_stdSimplex (h_nonneg := h_nonneg) (h_le_one := h_le_one)
  | solve | apply _root_.simplex_vertex_weight_recursion_mem_stdSimplex <;> assumption

#print axioms recovered_1

lemma recovered_2
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k j, (∏ n ∈ Finset.range k, (1 - lam n)) * v0 j ≤ w[k] j
  := by
  first
  | exact _root_.simplex_vertex_weight_recursion_prod_lower_bound
  | exact _root_.simplex_vertex_weight_recursion_prod_lower_bound (h_nonneg := h_nonneg) (h_le_one := h_le_one)
  | solve | apply _root_.simplex_vertex_weight_recursion_prod_lower_bound <;> assumption

#print axioms recovered_2

lemma recovered_3
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_lt_one : ∀ k, lam k < 1)
    (hs : Summable lam) :
    ∃ δ > 0, ∀ k j, δ * v0 j ≤ w[k] j := by
  first
  | exact _root_.simplex_vertex_weight_recursion_lower_bound_of_summable
  | exact _root_.simplex_vertex_weight_recursion_lower_bound_of_summable (h_nonneg := h_nonneg) (h_lt_one := h_lt_one) (hs := hs)
  | solve | apply _root_.simplex_vertex_weight_recursion_lower_bound_of_summable <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_39dc2bdea3d5461d25ae1f5f
