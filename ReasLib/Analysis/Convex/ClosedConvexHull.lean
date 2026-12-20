/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed convex hulls and weighted sequence averages

The closed convex hull is the intersection of all closed convex
supersets. In a real normed space it is the closure of the convex hull,
and in a locally convex space continuous linear functionals describe
that closure by intersecting their lower sets.

For a bounded sequence, triangular convex averages approach the
closed convex hull of each fixed tail when the weight of every fixed
index tends to zero. The proof normalizes the weights in the tail
and bounds the distance using the total weight of the discarded prefix.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, second edition (2017), Chapters 3 and 5.
-/

public section

universe u v

/-- In a module with a topology over a partially ordered semiring, the closed convex hull of `C`
is the intersection of all closed convex supersets of `C`. -/
theorem closedConvexHull_eq_iInter (𝕜 : Type u) {E : Type v}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (C : Set E) :
    closedConvexHull 𝕜 C = ⋂ (D : Set E) (_ : C ⊆ D) (_ : Convex 𝕜 D) (_ : IsClosed D), D := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iInter]
    intro D hCD hConv hClosed
    exact closedConvexHull_min hCD hConv hClosed hx
  · intro x hx
    simp only [Set.mem_iInter] at hx
    exact hx (closedConvexHull 𝕜 C) (subset_closedConvexHull (𝕜 := 𝕜))
      convex_closedConvexHull isClosed_closedConvexHull

namespace ReasLib.Analysis.Convex

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- In a real locally convex topological vector space, the closure of the convex hull of `S`
is the intersection of the lower sets defined by continuous linear functionals `l`.
The lower set for `l` consists of points `x` with `l x ≤ l y` for some `y` in that closure. -/
theorem closure_convexHull_eq_iInter_dualLowerSets (S : Set E) :
    closure (convexHull ℝ S) =
      ⋂ l : StrongDual ℝ E, {x : E | ∃ y ∈ closure (convexHull ℝ S), l x ≤ l y} :=
  (_root_.iInter_halfSpaces_eq ((convex_convexHull ℝ S).closure) isClosed_closure).symm

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed convex hull of the tail `{y n | m ≤ n}` of a sequence `y`. -/
@[expose] def tailClosedConvexHull (y : ℕ → E) (m : ℕ) : Set E :=
  closedConvexHull ℝ (y '' Set.Ici m)

-- Proof sketch: if `m ≤ n`, then `y n` belongs to the image `y '' Set.Ici m`; this image is
-- contained in its closed convex hull.
/-- Every term of a sequence tail belongs to the corresponding tail closed convex hull. -/
theorem mem_tailClosedConvexHull (y : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    y n ∈ tailClosedConvexHull y m := by
  exact subset_closedConvexHull ⟨n, hmn, rfl⟩

end

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull of the closure of a subset of a real normed space is contained in the
closure of its convex hull. -/
theorem convexHull_closure_subset_closure_convexHull (C : Set E) :
    convexHull ℝ (closure C) ⊆ closure (convexHull ℝ C) := by
  -- The closed convex hull is unchanged by taking closure.
  calc
    convexHull ℝ (closure C) ⊆ closedConvexHull ℝ (closure C) :=
      convexHull_subset_closedConvexHull
    _ = closedConvexHull ℝ C := closedConvexHull_closure_eq_closedConvexHull
    _ = closure (convexHull ℝ C) := closedConvexHull_eq_closure_convexHull

/-- The closure of the convex hull of a subset of a real normed space is its closed convex
hull. -/
theorem closure_convexHull_eq_closedConvexHull (C : Set E) :
    closure (convexHull ℝ C) = closedConvexHull ℝ C :=
  (closedConvexHull_eq_closure_convexHull (s := C)).symm

section

open Filter
open scoped Topology

variable {y : ℕ → E} {α : ℕ → ℕ → ℝ}

/-- Splitting the total mass at `m` rewrites the tail mass as
`1 -` the prefix mass. -/
private lemma tail_weight_eq_one_sub_prefix_weight
    (hα_sum : ∀ n, Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k) = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    Finset.sum (Finset.Ico m (n + 1)) (fun k ↦ α n k) =
      1 - Finset.sum (Finset.range m) (fun k ↦ α n k) := by
  have hsplit :=
    Finset.sum_range_add_sum_Ico (f := fun k ↦ α n k) (Nat.le_trans hmn (Nat.le_succ n))
  rw [hα_sum n] at hsplit
  linarith

/-- The norm of a finite nonnegatively weighted sum of vectors of norm at most `μ` is bounded
by `μ` times the total weight. -/
private lemma norm_weighted_sum_le_mul_weight_sum
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → E) {μ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, ‖z i‖ ≤ μ) :
    ‖Finset.sum s (fun i ↦ w i • z i)‖ ≤ μ * Finset.sum s w := by
  calc
    ‖Finset.sum s (fun i ↦ w i • z i)‖ ≤ Finset.sum s (fun i ↦ ‖w i • z i‖) := norm_sum_le _ _
    _ = Finset.sum s (fun i ↦ w i * ‖z i‖) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    _ ≤ Finset.sum s (fun i ↦ w i * μ) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (hz i hi) (hw i hi)
    _ = μ * Finset.sum s w := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring

/-- A tail center of mass with positive total weight and nonnegative coefficients belongs to
the closed convex hull of the sequence tail starting at `m`. -/
private theorem tail_centerMass_mem_tailClosedConvexHull
    (hα_nonneg : ∀ n k, k ≤ n → 0 ≤ α n k)
    {m n : ℕ}
    (hτ : 0 < Finset.sum (Finset.Ico m (n + 1)) (fun k ↦ α n k)) :
    (Finset.Ico m (n + 1)).centerMass (fun k ↦ α n k) y ∈ tailClosedConvexHull y m := by
  have hconv :
      (Finset.Ico m (n + 1)).centerMass (fun k ↦ α n k) y ∈ convexHull ℝ (y '' Set.Ici m) := by
    refine Finset.centerMass_mem_convexHull _ ?_ hτ ?_
    · intro k hk
      exact hα_nonneg n k (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)
    · intro k hk
      exact ⟨k, Finset.mem_Ico.mp hk |>.1, rfl⟩
  exact convexHull_subset_closedConvexHull hconv

/-- If a sequence `y` in a real normed space is bounded, its triangular weighted averages
approach the closed convex hull of each fixed tail. The weights are nonnegative on each row's
support, each row sums to one, and each fixed coefficient column tends to zero. -/
theorem tendsto_infDist_weightedAverage_tailClosedConvexHull
    (hy_bounded : Bornology.IsBounded (Set.range y))
    (hα_nonneg : ∀ n k, k ≤ n → 0 ≤ α n k)
    (hα_sum : ∀ n, Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k) = 1)
    (hα_tendsto : ∀ k, Tendsto (fun n ↦ α n k) atTop (𝓝 0)) (m : ℕ) :
    Tendsto
      (fun n ↦ Metric.infDist
        (Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)) (tailClosedConvexHull y m))
      atTop (𝓝 0) := by
  let xBar : ℕ → E := fun n ↦ Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)
  rcases isBounded_iff_forall_norm_le.mp hy_bounded with ⟨μ, hμ⟩
  have hy_norm_le : ∀ k : ℕ, ‖y k‖ ≤ μ := by
    intro k
    exact hμ _ (Set.mem_range_self k)
  let s : ℕ → ℝ := fun n ↦ Finset.sum (Finset.range m) (fun k ↦ α n k)
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    simpa [s] using
      (tendsto_finsetSum (a := fun _ ↦ (0 : ℝ)) (Finset.range m)
        (fun k _ ↦ hα_tendsto k))
  have hs_lt_one : ∀ᶠ n in atTop, s n < 1 := by
    simpa [s] using hs_tendsto.eventually (Iio_mem_nhds one_pos)
  have hupper :
      ∀ᶠ n in atTop, Metric.infDist (xBar n) (tailClosedConvexHull y m) ≤ 2 * μ * s n := by
    filter_upwards [eventually_ge_atTop m, hs_lt_one] with n hmn hslt
    let τ : ℝ := Finset.sum (Finset.Ico m (n + 1)) (fun k ↦ α n k)
    let z : E := (Finset.Ico m (n + 1)).centerMass (fun k ↦ α n k) y
    have hτ_eq : τ = 1 - s n := by
      simpa [τ, s] using tail_weight_eq_one_sub_prefix_weight hα_sum hmn
    have hs_nonneg_n : 0 ≤ s n := by
      -- Once `n ≥ m`, every prefix index lies in the admissible range `k ≤ n`.
      exact Finset.sum_nonneg fun k hk ↦
        hα_nonneg n k (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hk)) hmn)
    have hτ_pos : 0 < τ := by
      rw [hτ_eq]
      linarith
    have hz_mem : z ∈ tailClosedConvexHull y m := by
      -- The tail comparison point is the normalized tail center of mass of the sequence.
      simpa [z] using
        tail_centerMass_mem_tailClosedConvexHull
          (y := y) (α := α) hα_nonneg hτ_pos
    have hz_norm_le : ‖z‖ ≤ μ := by
      have hz_ball : z ∈ Metric.closedBall (0 : E) μ := by
        apply (convex_closedBall (0 : E) μ).centerMass_mem
        · intro k hk
          exact hα_nonneg n k (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)
        · simpa [z, τ] using hτ_pos
        · intro k hk
          simpa [Metric.mem_closedBall, dist_eq_norm] using hy_norm_le k
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball
    have hprefix_norm :
        ‖Finset.sum (Finset.range m) (fun k ↦ α n k • y k)‖ ≤ μ * s n := by
      -- Bounding the prefix part uses the uniform norm bound on `y`.
      simpa [s, mul_comm, mul_left_comm, mul_assoc] using
        norm_weighted_sum_le_mul_weight_sum
          (s := Finset.range m) (w := fun k ↦ α n k) (z := y)
          (fun k hk ↦
            hα_nonneg n k (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hk)) hmn))
          (fun k _hk ↦ hy_norm_le k)
    have htail_eq :
        τ • z = Finset.sum (Finset.Ico m (n + 1)) (fun k ↦ α n k • y k) := by
      -- Unfolding `centerMass` identifies the normalized tail average with the tail sum.
      simp [z, τ, Finset.centerMass, hτ_pos.ne', smul_smul]
    have hx_decomp :
        xBar n =
          Finset.sum (Finset.range m) (fun k ↦ α n k • y k) + τ • z := by
      -- Split the full weighted average into the prefix contribution and the tail center of mass.
      calc
        xBar n = Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k) := by rfl
        _ =
            Finset.sum (Finset.range m) (fun k ↦ α n k • y k) +
              Finset.sum (Finset.Ico m (n + 1)) (fun k ↦ α n k • y k) := by
              simpa [xBar] using
                (Finset.sum_range_add_sum_Ico
                  (f := fun k ↦ α n k • y k) (Nat.le_trans hmn (Nat.le_succ n))).symm
        _ =
            Finset.sum (Finset.range m) (fun k ↦ α n k • y k) + τ • z := by
              rw [← htail_eq]
    have hz_scaled_norm : ‖s n • z‖ ≤ μ * s n := by
      calc
        ‖s n • z‖ = |s n| * ‖z‖ := norm_smul _ _
        _ = s n * ‖z‖ := by rw [abs_of_nonneg hs_nonneg_n]
        _ ≤ s n * μ := by gcongr
        _ = μ * s n := by ring
    have hxz :
        xBar n - z = Finset.sum (Finset.range m) (fun k ↦ α n k • y k) - s n • z := by
      have hτ_sub : τ - 1 = -s n := by
        rw [hτ_eq]
        ring
      calc
        xBar n - z =
            (Finset.sum (Finset.range m) (fun k ↦ α n k • y k) + τ • z) - z := by
          rw [hx_decomp]
        _ = Finset.sum (Finset.range m) (fun k ↦ α n k • y k) + (τ • z - z) := by
          abel_nf
        _ =
            Finset.sum (Finset.range m) (fun k ↦ α n k • y k) +
              (τ • z + (-1 : ℝ) • z) := by
                simp [sub_eq_add_neg]
        _ = Finset.sum (Finset.range m) (fun k ↦ α n k • y k) + ((τ - 1) • z) := by
          rw [← add_smul]
          simp [sub_eq_add_neg]
        _ = Finset.sum (Finset.range m) (fun k ↦ α n k • y k) - s n • z := by
          rw [hτ_sub, neg_smul]
          abel_nf
    have hdist_le : dist (xBar n) z ≤ 2 * μ * s n := by
      -- The prefix mass controls both the prefix sum and the correction from renormalizing
      -- the tail weights.
      calc
        dist (xBar n) z = ‖xBar n - z‖ := by rw [dist_eq_norm]
        _ = ‖Finset.sum (Finset.range m) (fun k ↦ α n k • y k) - s n • z‖ := by rw [hxz]
        _ ≤ ‖Finset.sum (Finset.range m) (fun k ↦ α n k • y k)‖ + ‖s n • z‖ := norm_sub_le _ _
        _ ≤ μ * s n + μ * s n := by gcongr
        _ = 2 * μ * s n := by ring
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans hdist_le
  have hupper_tendsto : Tendsto (fun n ↦ 2 * μ * s n) atTop (𝓝 0) := by
    simpa [s, mul_assoc] using hs_tendsto.const_mul (2 * μ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hupper hupper_tendsto

end

end ReasLib.Analysis.Convex
