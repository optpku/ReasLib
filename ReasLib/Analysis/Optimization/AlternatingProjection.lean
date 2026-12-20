/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.MetricSpace.Fejer
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Convergence of alternating projections

For two closed convex sets with nonempty intersection in a real Hilbert space, each
full projection step decreases the squared distance to any point of the intersection
by at least the squared distance from the current iterate to the first set. This gives
a bound on the smallest such distance among the first `k + 1` iterates and shows that
these distances tend to zero. In finite dimension, the iterates converge in norm to
a point of the intersection.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

@[expose] public section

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

/-- One full alternating-projection step decreases the squared distance
to every point of `S₁ ∩ S₂` by at least the squared distance to `S₁`. -/
lemma alternating_projection_sqdist_step_le {s : E} (hs : s ∈ S₁ ∩ S₂) (k : ℕ) :
    dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) s ^ (2 : ℕ) ≤
      dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) s ^ (2 : ℕ) - infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) S₁ ^ (2 : ℕ) := by
  let p : E :=
    metricProjection S₁ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex
      ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E)
  have hstep₁ :
      dist p s ^ (2 : ℕ) + infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) S₁ ^ (2 : ℕ) ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) s ^ (2 : ℕ) :=
    metricProjection_sqdist_drop_le
      (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex hs.1
  have hstep₂_raw :
      dist
          (metricProjection S₂ (hinter.mono Set.inter_subset_right) hS₂_closed
            hS₂_convex p : E) s ^ (2 : ℕ) +
        infDist p S₂ ^ (2 : ℕ) ≤
      dist p s ^ (2 : ℕ) :=
    metricProjection_sqdist_drop_le
      (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex hs.2
  have hstep₂ :
      dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) s ^ (2 : ℕ) ≤ dist p s ^ (2 : ℕ) := by
    -- The second projection also drops squared distance, and its extra nonnegative term can be
    -- discarded.
    have hstep₂_raw' :
        dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) s ^ (2 : ℕ) + infDist p S₂ ^ (2 : ℕ) ≤ dist p s ^ (2 : ℕ) := by
      simpa [p, alternating_projection_method_succ] using hstep₂_raw
    nlinarith [hstep₂_raw', sq_nonneg (infDist p S₂)]
  have hstep₁' :
      dist p s ^ (2 : ℕ) ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) s ^ (2 : ℕ) - infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) S₁ ^ (2 : ℕ) := by
    nlinarith [hstep₁]
  exact le_trans hstep₂ hstep₁'

/-- The prefix sum of squared distances to `S₁`, together with the
current squared distance to a point of `S₁ ∩ S₂`, is controlled by the initial squared distance. -/
lemma alternating_projection_prefix_sqdist_le {s : E} (hs : s ∈ S₁ ∩ S₂) (K : ℕ) :
    (Finset.sum (Finset.range (K + 1)) fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) +
        dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) s ^ (2 : ℕ) ≤
      dist (x0 : E) s ^ (2 : ℕ) := by
  induction K with
  | zero =>
      -- The base case is exactly the one-step descent from the initial point.
      have hstep := alternating_projection_sqdist_step_le
        (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
        (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
        hs 0
      have hstep' :
          infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (0)) : E) S₁ ^ (2 : ℕ) + dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (1)) : E) s ^ (2 : ℕ) ≤
            dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (0)) : E) s ^ (2 : ℕ) := by
        nlinarith [hstep]
      simpa using! hstep'
  | succ K ih =>
      have hstep :=
        alternating_projection_sqdist_step_le
          (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
          (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
          hs (K + 1)
      have hstep' :
          infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) S₁ ^ (2 : ℕ) + dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 2)) : E) s ^ (2 : ℕ) ≤
            dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) s ^ (2 : ℕ) := by
        nlinarith [hstep]
      -- Append the next descent estimate to the already-telescoped prefix.
      calc
        (Finset.sum (Finset.range (K + 2)) fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) +
            dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 2)) : E) s ^ (2 : ℕ)
            =
          (Finset.sum (Finset.range (K + 1)) fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) +
            (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) S₁ ^ (2 : ℕ) + dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 2)) : E) s ^ (2 : ℕ)) := by
              rw [Finset.sum_range_succ]
              ring
        _ ≤
          (Finset.sum (Finset.range (K + 1)) fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) +
            dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) s ^ (2 : ℕ) := by
              gcongr
        _ ≤ dist (x0 : E) s ^ (2 : ℕ) := ih

/-- The telescoping estimate bounds every prefix sum of the squared
distances to `S₁` by the initial squared distance to `S₁ ∩ S₂`. -/
lemma alternating_projection_sum_sq_infDist_le {s : E} (hs : s ∈ S₁ ∩ S₂) (K : ℕ) :
    Finset.sum (Finset.range (K + 1)) (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) ≤
      dist (x0 : E) s ^ (2 : ℕ) := by
  have hprefix :=
    alternating_projection_prefix_sqdist_le
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
      hs K
  -- Dropping the terminal squared-distance term keeps a valid upper bound.
  nlinarith [hprefix, sq_nonneg (dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (K + 1)) : E) s)]

/-- The alternating-projection sequence is Fejér monotone with respect
to `S₁ ∩ S₂`. -/
lemma alternating_projection_fejer {s : E} (hs : s ∈ S₁ ∩ S₂) (k : ℕ) :
    dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) s ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) s := by
  have hstep :=
    alternating_projection_sqdist_step_le
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
      hs k
  have hsq :
      dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) s ^ (2 : ℕ) ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) s ^ (2 : ℕ) := by
    nlinarith [hstep, sq_nonneg (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) S₁)]
  -- Distances are nonnegative, so monotonicity of squares gives monotonicity of distances.
  rw [sq_le_sq, abs_of_nonneg (dist_nonneg), abs_of_nonneg (dist_nonneg)] at hsq
  exact hsq

/-- The distance from the alternating-projection iterates to `S₁`
converges to zero. -/
lemma alternating_projection_infDist_tendsto_zero :
    Filter.Tendsto (fun k ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) S₁) Filter.atTop (nhds 0) := by
  let s : E := Classical.choose hinter
  have hs : s ∈ S₁ ∩ S₂ := Classical.choose_spec hinter
  have hsum_bound :
      ∀ n : ℕ,
        Finset.sum (Finset.range n) (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) ≤
          dist (x0 : E) s ^ (2 : ℕ) := by
    intro n
    cases n with
    | zero =>
        simpa using sq_nonneg (dist (x0 : E) s)
    | succ K =>
        simpa using
          alternating_projection_sum_sq_infDist_le
            (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
            (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
            hs K
  have hsummable :
      Summable (fun n ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)) :=
    summable_of_sum_range_le (fun n ↦ sq_nonneg (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁)) hsum_bound
  have hsq_tendsto_zero :
      Filter.Tendsto (fun n ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)) Filter.atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have hinfDist_eq_sqrt :
      ∀ n : ℕ, infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ = Real.sqrt (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)) := by
    intro n
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    exact infDist_nonneg
  have hsqrt_tendsto :
      Filter.Tendsto (fun n ↦ Real.sqrt (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)))
        Filter.atTop (nhds 0) := by
    simpa using! Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto_zero
  -- Nonnegativity lets us recover `infDist` from the square root of its square.
  have hEq :
      (fun n ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁) =
        fun n ↦ Real.sqrt (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)) := by
    funext n
    exact hinfDist_eq_sqrt n
  rw [hEq]
  exact hsqrt_tendsto

/-- Among the first `k + 1` iterates of the alternating projection method,
there is an iterate whose distance to `S₁` is at most
`d_{S₁ ∩ S₂}(x^0) / √(k + 1)`. -/
theorem alternating_projection_exists_prefix_iterate_infDist_le (k : ℕ) :
    ∃ n ≤ k,
      infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ≤ infDist (x0 : E) (S₁ ∩ S₂) / Real.sqrt (k + 1) := by
  let T : Finset ℕ := Finset.range (k + 1)
  have hT_nonempty : T.Nonempty := by
    refine ⟨k, ?_⟩
    simp [T]
  obtain ⟨n, hnT, hnmin⟩ := Finset.exists_min_image T (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁) hT_nonempty
  have hn_le : n ≤ k := by
    simpa [T] using hnT
  let s0 :=
    metricProjection (S₁ ∩ S₂) hinter (hS₁_closed.inter hS₂_closed)
      (hS₁_convex.inter hS₂_convex) (x0 : E)
  have hsum_upper :
      Finset.sum T (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) ≤
        infDist (x0 : E) (S₁ ∩ S₂) ^ (2 : ℕ) := by
    have hsum :=
      alternating_projection_sum_sq_infDist_le
        (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
        (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
        s0.property k
    have hs0dist :
        infDist (x0 : E) (S₁ ∩ S₂) = dist (x0 : E) (s0 : E) := by
      simpa [s0] using
        infDist_eq_dist_metricProjection
          (S₁ ∩ S₂) hinter (hS₁_closed.inter hS₂_closed)
          (hS₁_convex.inter hS₂_convex) (x0 : E)
    simpa [T, hs0dist] using hsum
  have hmin_sq :
      ∀ i ∈ T, infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) ≤ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ) := by
    intro i hi
    have hmin : infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ≤ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ := hnmin i hi
    have hn_nonneg : 0 ≤ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ := infDist_nonneg
    have hi_nonneg : 0 ≤ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ := infDist_nonneg
    nlinarith
  have hsum_lower :
      ((k + 1 : ℕ) : ℝ) * infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) ≤
        Finset.sum T (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ)) := by
    simpa [T, nsmul_eq_mul] using
      Finset.card_nsmul_le_sum T (fun i ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (i)) : E) S₁ ^ (2 : ℕ))
        (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)) hmin_sq
  have hcount_mul :
      ((k + 1 : ℕ) : ℝ) * infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) ≤
        infDist (x0 : E) (S₁ ∩ S₂) ^ (2 : ℕ) :=
    le_trans hsum_lower hsum_upper
  have hn_nonneg : 0 ≤ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ := infDist_nonneg
  have h0_nonneg : 0 ≤ infDist (x0 : E) (S₁ ∩ S₂) := infDist_nonneg
  have hsqrt_pos : 0 < Real.sqrt (k + 1) := by
    positivity
  have hmul_le :
      infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ * Real.sqrt (k + 1) ≤ infDist (x0 : E) (S₁ ∩ S₂) := by
    have hsqrt_sq : Real.sqrt (k + 1) ^ (2 : ℕ) = (k + 1 : ℝ) := by
      rw [Real.sq_sqrt]
      positivity
    have hsq :
        (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ * Real.sqrt (k + 1)) ^ (2 : ℕ) ≤
          infDist (x0 : E) (S₁ ∩ S₂) ^ (2 : ℕ) := by
      let a : ℝ := infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ)
      calc
        (infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ * Real.sqrt (k + 1)) ^ (2 : ℕ)
            = infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) * (Real.sqrt (k + 1) ^ (2 : ℕ)) := by
                rw [mul_pow]
        _ = infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) * (k + 1 : ℝ) := by rw [hsqrt_sq]
        _ = a * ((k : ℝ) + 1) := by
              simp [a]
        _ = ((k : ℝ) + 1) * a := by ring
        _ = ((k + 1 : ℕ) : ℝ) * infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ^ (2 : ℕ) := by
              norm_num [a]
        _ ≤ infDist (x0 : E) (S₁ ∩ S₂) ^ (2 : ℕ) := hcount_mul
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg hn_nonneg (Real.sqrt_nonneg _)),
      abs_of_nonneg h0_nonneg] at hsq
    exact hsq
  have hbound :
      infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) S₁ ≤ infDist (x0 : E) (S₁ ∩ S₂) / Real.sqrt (k + 1) :=
    (le_div_iff₀ hsqrt_pos).2 hmul_le
  exact ⟨n, hn_le, hbound⟩

end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S₁ S₂ : Set E}
variable (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (hinter : (S₁ ∩ S₂).Nonempty) (x0 : S₂)

/-- Finite-dimensional compactness provides a sequential cluster point
for the alternating-projection trajectory. -/
lemma alternating_projection_has_mapClusterPt :
    ∃ y : E, MapClusterPt y Filter.atTop (fun n ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E)) := by
  have hinter_nonempty : (S₁ ∩ S₂).Nonempty := hinter
  let s : E := Classical.choose hinter_nonempty
  have hs : s ∈ S₁ ∩ S₂ := Classical.choose_spec hinter_nonempty
  let r : ℝ := dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (0)) : E) s
  have hball : ∀ n : ℕ, ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) ∈ Metric.closedBall s r := by
    intro n
    have hdist : dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) s ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (0)) : E) s := by
      induction n with
      | zero =>
          exact le_rfl
      | succ n ih =>
          exact le_trans
            (alternating_projection_fejer
              (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
              (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex)
              (hinter := hinter_nonempty) (x0 := x0)
              hs n)
            ih
    simpa [r, Metric.mem_closedBall] using hdist
  have hfreq :
      ∃ᶠ n in Filter.atTop, ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E) ∈ Metric.closedBall s r :=
    (Filter.Eventually.of_forall hball).frequently
  rcases (isCompact_closedBall s r).exists_mapClusterPt_of_frequently hfreq with ⟨y, -, hy⟩
  exact ⟨y, hy⟩

/-- Every sequential cluster point of the alternating-projection
trajectory lies in `S₁ ∩ S₂`. -/
lemma alternating_projection_cluster_point_mem_intersection {y : E}
    (hyCluster : MapClusterPt y Filter.atTop (fun n ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E))) :
    y ∈ S₁ ∩ S₂ := by
  have hyS₂ : y ∈ S₂ := by
    -- Closedness of `S₂` transfers membership from the entire trajectory to the cluster point.
    refine hS₂_closed.mem_of_mapClusterPt hyCluster ?_
    exact Filter.Eventually.of_forall fun n => ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n))).property
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hyCluster
  have hinfDist_zero :
      Filter.Tendsto (fun n ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (ψ n)) : E) S₁) Filter.atTop (nhds 0) :=
    (alternating_projection_infDist_tendsto_zero
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)).comp
      hψmono.tendsto_atTop
  have hinfDist_y :
      Filter.Tendsto (fun n ↦ infDist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (ψ n)) : E) S₁) Filter.atTop (nhds (infDist y S₁)) := by
    -- Continuity of `infDist` identifies the subsequential limit at the cluster point.
    have hcont :
        Filter.Tendsto (fun n ↦ infDist ((fun m ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (m)) : E)) (ψ n)) S₁) Filter.atTop
          (nhds (infDist y S₁)) :=
      ((Metric.continuous_infDist_pt S₁).tendsto y).comp hψtendsto
    simpa [Function.comp] using hcont
  have hy_infDist : infDist y S₁ = 0 :=
    tendsto_nhds_unique hinfDist_y hinfDist_zero
  have hyS₁ : y ∈ S₁ := by
    -- A closed set has positive distance from every exterior point, so zero distance forces
    -- membership.
    by_contra hy_not_mem
    have hpos : 0 < infDist y S₁ :=
      (hS₁_closed.notMem_iff_infDist_pos (hinter.mono Set.inter_subset_left)).1 hy_not_mem
    linarith
  exact ⟨hyS₁, hyS₂⟩

/-- The alternating projection sequence converges to a point of
`S₁ ∩ S₂`. -/
theorem alternating_projection_tendsto_point_in_intersection :
    ∃ xStar : E,
      xStar ∈ S₁ ∩ S₂ ∧
        Filter.Tendsto (fun k ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E)) Filter.atTop (nhds xStar) := by
  have hFejer : ∀ y ∈ S₁ ∩ S₂, ∀ k : ℕ, dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k + 1)) : E) y ≤ dist ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (k)) : E) y := by
    intro y hy k
    exact alternating_projection_fejer
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
      hy k
  have hlimitPoints_subset :
      {y : E | MapClusterPt y Filter.atTop (fun n ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E))} ⊆ S₁ ∩ S₂ := by
    intro y hy
    exact alternating_projection_cluster_point_mem_intersection
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
      hy
  have hlimitPoint : ∃ y : E, MapClusterPt y Filter.atTop (fun n ↦ ((alternating_projection_method S₁ S₂ (hinter.mono Set.inter_subset_left) hS₁_closed hS₁_convex (hinter.mono Set.inter_subset_right) hS₂_closed hS₂_convex x0 (n)) : E)) :=
    alternating_projection_has_mapClusterPt
      (hS₁_closed := hS₁_closed) (hS₁_convex := hS₁_convex)
      (hS₂_closed := hS₂_closed) (hS₂_convex := hS₂_convex) (hinter := hinter) (x0 := x0)
  obtain ⟨xStar, hxStarCluster, hxStarTendsto⟩ :=
    tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo hFejer hlimitPoints_subset hlimitPoint
  exact ⟨xStar, hlimitPoints_subset hxStarCluster, hxStarTendsto⟩

end
