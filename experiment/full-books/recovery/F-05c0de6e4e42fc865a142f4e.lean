import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_05c0de6e4e42fc865a142f4e



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- Theorem 8.16 is `source-facing`: it is about convergence of a sequence under the Chapter 8
Fejér-monotonicity condition, while the canonical mathlib notion for a "limit point of a
sequence" is `MapClusterPt _ atTop x`. The source proof uses an already existing limit point, so
that hidden dependency is made explicit rather than being buried in a surrogate boundedness
package. -/

-- Proof sketch: choose a sequential cluster point `y` of `x`; the subset hypothesis puts `y` in
-- `S`, so Fejér monotonicity makes `n ↦ dist (x n) y` antitone. Extract a subsequence converging to
-- `y` from the cluster-point hypothesis; along that subsequence the distance to `y` tends to `0`.
-- An antitone nonnegative real sequence with a subsequence tending to `0` must itself tend to `0`,
-- hence `x` tends to `y`.
/-  Helper for Theorem 8.16: fixing a point of `S` turns the Fejér inequalities into an antitone
distance profile. -/

lemma recovered_0
    {x : ℕ → α} {S : Set α} {y : α}
    (hFejer : ∀ z ∈ S, ∀ k : ℕ, dist (x (k + 1)) z ≤ dist (x k) z)
    (hyS : y ∈ S) :
    Antitone (fun k ↦ dist (x k) y) := by
  first
  | exact _root_.dist_antitone_of_fejer_point
  | solve | apply _root_.dist_antitone_of_fejer_point <;> assumption

#print axioms recovered_0

lemma recovered_1
    {x : ℕ → α} {y : α}
    (hy : MapClusterPt y Filter.atTop x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0) := by
  first
  | exact _root_.subseq_dist_tendsto_zero_of_mapClusterPt
  | solve | apply _root_.subseq_dist_tendsto_zero_of_mapClusterPt <;> assumption

#print axioms recovered_1

lemma recovered_2
    {x : ℕ → α} {y : α}
    (hAnti : Antitone (fun k ↦ dist (x k) y))
    (hSubseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_of_antitone_dist_subseq_tendsto_zero
  | solve | apply _root_.tendsto_of_antitone_dist_subseq_tendsto_zero <;> assumption

#print axioms recovered_2

theorem recovered_3
    {x : ℕ → α} {S : Set α}
    (hFejer : ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y)
    (hlimitPoints_subset : {y : α | MapClusterPt y Filter.atTop x} ⊆ S)
    (hlimitPoint : ∃ y : α, MapClusterPt y Filter.atTop x) :
    ∃ y : α, MapClusterPt y Filter.atTop x ∧ Filter.Tendsto x Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
  | solve | apply _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo <;> assumption

#print axioms recovered_3
end



end Recovery_F_05c0de6e4e42fc865a142f4e
