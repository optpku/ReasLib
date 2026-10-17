import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Corollary_8_22
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58593afc5ca1e5e0b9b31a35






-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open scoped BigOperators

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S₁ S₂ : Set E}
variable (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (hinter : (S₁ ∩ S₂).Nonempty) (x0 : S₂)

local notation "x[" k "]" =>
  alternating_projection_method S₁ S₂
    (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex
    (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 k

/-  Helper for Corollary 8.22: one metric-projection step decreases the squared distance to each
point of the set by at least the squared distance from the current point to the set. -/

lemma recovered_0 {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    {x y : E} (hy : y ∈ C) :
    dist (metricProjection C hC_nonempty hC_closed hC_convex x : E) y ^ (2 : ℕ) +
        infDist x C ^ (2 : ℕ) ≤
      dist x y ^ (2 : ℕ) := by
  first
  | exact _root_.metricProjection_sqdist_drop_le
  | exact _root_.metricProjection_sqdist_drop_le (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.metricProjection_sqdist_drop_le <;> assumption

#print axioms recovered_0

lemma recovered_1 {s : E} (hs : s ∈ S₁ ∩ S₂) (k : ℕ) :
    dist (x[k + 1] : E) s ^ (2 : ℕ) ≤
      dist (x[k] : E) s ^ (2 : ℕ) - infDist (x[k] : E) S₁ ^ (2 : ℕ) := by
  first
  | exact _root_.alternating_projection_sqdist_step_le
  | exact _root_.alternating_projection_sqdist_step_le (s := s) (hs := hs) (k := k)
  | solve | apply _root_.alternating_projection_sqdist_step_le <;> assumption

#print axioms recovered_1

lemma recovered_2 {s : E} (hs : s ∈ S₁ ∩ S₂) (K : ℕ) :
    (Finset.sum (Finset.range (K + 1)) fun i ↦ infDist (x[i] : E) S₁ ^ (2 : ℕ)) +
        dist (x[K + 1] : E) s ^ (2 : ℕ) ≤
      dist (x0 : E) s ^ (2 : ℕ) := by
  first
  | exact _root_.alternating_projection_prefix_sqdist_le
  | exact _root_.alternating_projection_prefix_sqdist_le (s := s) (hs := hs) (K := K)
  | solve | apply _root_.alternating_projection_prefix_sqdist_le <;> assumption

#print axioms recovered_2

lemma recovered_3 {s : E} (hs : s ∈ S₁ ∩ S₂) (K : ℕ) :
    Finset.sum (Finset.range (K + 1)) (fun i ↦ infDist (x[i] : E) S₁ ^ (2 : ℕ)) ≤
      dist (x0 : E) s ^ (2 : ℕ) := by
  first
  | exact _root_.alternating_projection_sum_sq_infDist_le
  | exact _root_.alternating_projection_sum_sq_infDist_le (s := s) (hs := hs) (K := K)
  | solve | apply _root_.alternating_projection_sum_sq_infDist_le <;> assumption

#print axioms recovered_3

lemma recovered_4 {s : E} (hs : s ∈ S₁ ∩ S₂) (k : ℕ) :
    dist (x[k + 1] : E) s ≤ dist (x[k] : E) s := by
  first
  | exact _root_.alternating_projection_fejer
  | exact _root_.alternating_projection_fejer (s := s) (hs := hs) (k := k)
  | solve | apply _root_.alternating_projection_fejer <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    Filter.Tendsto (fun k ↦ infDist (x[k] : E) S₁) Filter.atTop (nhds 0) := by
  first
  | exact _root_.alternating_projection_infDist_tendsto_zero
  | solve | apply _root_.alternating_projection_infDist_tendsto_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 (k : ℕ) :
    ∃ n ≤ k,
      infDist (x[n] : E) S₁ ≤ infDist (x0 : E) (S₁ ∩ S₂) / Real.sqrt (k + 1) := by
  first
  | exact _root_.alternating_projection_exists_prefix_iterate_infDist_le
  | exact _root_.alternating_projection_exists_prefix_iterate_infDist_le (k := k)
  | solve | apply _root_.alternating_projection_exists_prefix_iterate_infDist_le <;> assumption

#print axioms recovered_6
end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S₁ S₂ : Set E}
variable (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (hinter : (S₁ ∩ S₂).Nonempty) (x0 : S₂)

local notation "x[" k "]" =>
  alternating_projection_method S₁ S₂
    (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex
    (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 k

/-  Helper for Corollary 8.22: finite-dimensional compactness provides a sequential cluster point
for the alternating-projection trajectory. -/

lemma recovered_7 :
    ∃ y : E, MapClusterPt y Filter.atTop (fun n ↦ (x[n] : E)) := by
  first
  | exact _root_.alternating_projection_has_mapClusterPt
  | solve | apply _root_.alternating_projection_has_mapClusterPt <;> assumption

#print axioms recovered_7

lemma recovered_8 {y : E}
    (hyCluster : MapClusterPt y Filter.atTop (fun n ↦ (x[n] : E))) :
    y ∈ S₁ ∩ S₂ := by
  first
  | exact _root_.alternating_projection_cluster_point_mem_intersection
  | exact _root_.alternating_projection_cluster_point_mem_intersection (y := y) (hyCluster := hyCluster)
  | solve | apply _root_.alternating_projection_cluster_point_mem_intersection <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    ∃ xStar : E,
      xStar ∈ S₁ ∩ S₂ ∧
        Filter.Tendsto (fun k ↦ (x[k] : E)) Filter.atTop (nhds xStar) := by
  first
  | exact _root_.alternating_projection_tendsto_point_in_intersection
  | solve | apply _root_.alternating_projection_tendsto_point_in_intersection <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_58593afc5ca1e5e0b9b31a35
