/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ClusterPt
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.ExactStep
import Mathlib.Analysis.Calculus.FDeriv.Prod
import ReasLib.Analysis.Convex.Optimality

/-!
# Cluster points of exact two-block minimization

For a continuous real-valued objective, any cluster point of exact
alternating minimization minimizes both coordinate slices through that
point. The proof uses objective descent and continuity to pass the
comparisons with slice competitors to the limit.

The global optimality theorem treats a jointly convex, continuously
differentiable objective on a product of finite-dimensional real normed
spaces, with strict convexity on every slice in one fixed block. The two
slice minima force the Fréchet derivative to vanish.
-/

public section

universe u v

open Filter

namespace AlternatingMinimization

/-- A cluster point of exact alternating minimization for a continuous real-valued
objective minimizes the objective on both coordinate slices through that point. -/
theorem slice_minima_of_clusterPt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {objective : X × Y → ℝ} {iterates : ℕ → X × Y} {cluster : X × Y}
    (hContinuous : Continuous objective)
    (hStep : ∀ k : ℕ, iterates (k + 1) ∈ exactStep objective (iterates k))
    (hCluster : MapClusterPt cluster atTop iterates) :
    IsMinOn (fun x ↦ objective (x, cluster.2)) Set.univ cluster.1 ∧
      IsMinOn (fun y ↦ objective (cluster.1, y)) Set.univ cluster.2 := by
  -- Objective descent puts the cluster value below the value at every iteration.
  have hAntitone : Antitone (objective ∘ iterates) :=
    antitone_nat_of_succ_le (fun k ↦ exactStep_objective_le_first_slice (hStep k) (iterates k).1)
  have hLower (k : ℕ) : objective cluster ≤ objective (iterates k) := by
    -- The comparison set is closed and eventually contains the iterates.
    exact (isClosed_le hContinuous (continuous_const (y := objective (iterates k)))).mem_of_mapClusterPt
      hCluster (by
        filter_upwards [eventually_ge_atTop k] with index hIndex
        exact hAntitone hIndex)
  refine ⟨isMinOn_univ_iff.2 ?_, isMinOn_univ_iff.2 ?_⟩
  · -- The outgoing sweep bounds every first-block competitor at the old second block.
    intro candidate
    have hSlice : Continuous (fun state : X × Y ↦ objective (candidate, state.2)) :=
      hContinuous.comp (continuous_const.prodMk continuous_snd)
    refine (isClosed_le (continuous_const (y := objective cluster)) hSlice).mem_of_mapClusterPt
      hCluster ?_
    exact Eventually.of_forall (fun k ↦
      (hLower (k + 1)).trans (exactStep_objective_le_first_slice (hStep k) candidate))
  · -- The incoming sweep gives second-block minimality at all positive indices.
    intro candidate
    have hSlice : Continuous (fun state : X × Y ↦ objective (state.1, candidate)) :=
      hContinuous.comp (continuous_fst.prodMk continuous_const)
    refine (isClosed_le hContinuous hSlice).mem_of_mapClusterPt hCluster ?_
    filter_upwards [eventually_ge_atTop 1] with index hIndex
    cases index with
    | zero => exact (Nat.not_succ_le_zero 0 hIndex).elim
    | succ k => exact isMinOn_univ_iff.1 ((mem_exactStep_iff _ _ _).1 (hStep k)).2 candidate

/-- The Fréchet derivative vanishes at a point minimizing both coordinate slices. -/
private lemma derivative_eq_zero_of_slice_minima {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {objective : X × Y → ℝ} {point : X × Y} {D : (X × Y) →L[ℝ] ℝ}
    (hDeriv : HasFDerivAt objective D point)
    (hFirst : IsMinOn (fun x ↦ objective (x, point.2)) Set.univ point.1)
    (hSecond : IsMinOn (fun y ↦ objective (point.1, y)) Set.univ point.2) : D = 0 := by
  -- The chain rule and Fermat's theorem make the derivative zero on each block.
  have hLeft : D.comp (ContinuousLinearMap.inl ℝ X Y) = 0 :=
    (hFirst.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hDeriv.comp point.1 (hasFDerivAt_prodMk_left point.1 point.2))
  have hRight : D.comp (ContinuousLinearMap.inr ℝ X Y) = 0 :=
    (hSecond.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hDeriv.comp point.2 (hasFDerivAt_prodMk_right point.1 point.2))
  -- A linear map on the product is determined by its two restrictions.
  refine ContinuousLinearMap.prod_ext ?_ ?_
  · simpa only [ContinuousLinearMap.zero_comp] using hLeft
  · simpa only [ContinuousLinearMap.zero_comp] using hRight

/-- For a jointly convex, continuously differentiable objective on a product of
finite-dimensional real normed spaces, strict convexity on every slice in one fixed
block ensures that every cluster point of the exact sweep iterates is a global
minimizer. -/
theorem isMinOn_of_clusterPt {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (objective : X × Y → ℝ) (iterates : ℕ → X × Y) (cluster : X × Y)
    (hConvex : ConvexOn ℝ Set.univ objective) (hSmooth : ContDiff ℝ 1 objective)
    (hStrict : (∀ y : Y, StrictConvexOn ℝ Set.univ (fun x : X ↦ objective (x, y))) ∨
      (∀ x : X, StrictConvexOn ℝ Set.univ (fun y : Y ↦ objective (x, y))))
    (hStep : ∀ k : ℕ, iterates (k + 1) ∈ exactStep objective (iterates k))
    (hCluster : MapClusterPt cluster Filter.atTop iterates) :
    IsMinOn objective Set.univ cluster := by
  -- The two slice minima force stationarity, which suffices by joint convexity.
  obtain ⟨hFirst, hSecond⟩ := slice_minima_of_clusterPt hSmooth.continuous hStep hCluster
  have hDeriv := (hSmooth.differentiable_one cluster).hasFDerivAt
  have hZero := derivative_eq_zero_of_slice_minima hDeriv hFirst hSecond
  exact (hConvex.isMinOn_univ_iff_fderiv_eq_zero hDeriv.differentiableAt).2
    (hDeriv.fderiv.trans hZero)

end AlternatingMinimization
