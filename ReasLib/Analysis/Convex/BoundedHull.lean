/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Convex
public import ReasLib.Analysis.MetricSpace.Bounded

/-!
# Boundedness from convex hulls of sequence prefixes

The convex hull of each finite prefix of a sequence lies in the convex hull
of its full range. If the original sequence is bounded, any two sequences
whose terms lie in the corresponding prefix hulls have bounded joint range
with the original sequence. A uniform squared-distance bound from a fixed
point is sufficient for the original sequence to be bounded.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2nd ed., 2018), Chapter 6.
-/

public section

namespace ReasLib.Analysis.Convex

universe u

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real convex hull of the finite prefix `v 0, ..., v k` lies in the convex hull of the
full range of `v`. -/
lemma convexHull_prefix_range_subset (v : ℕ → E) (k : ℕ) :
    convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) ⊆ convexHull ℝ (Set.range v) := by
  refine convexHull_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

/-- If `v` has bounded range and each `x k` and `y k` lies in the convex hull of the finite
prefix `v 0, ..., v k`, then the union of the three ranges is bounded. -/
theorem isBounded_union_range_of_prefix_convexHull
    (v x y : ℕ → E)
    (hx : ∀ k, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
    (hy : ∀ k, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
    (hv : Bornology.IsBounded (Set.range v)) :
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y) := by
  have hconv : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    isBounded_convexHull.2 hv
  have hx_subset : Set.range x ⊆ convexHull ℝ (Set.range v) := by
    rintro _ ⟨k, rfl⟩
    exact convexHull_prefix_range_subset v k (hx k)
  have hy_subset : Set.range y ⊆ convexHull ℝ (Set.range v) := by
    rintro _ ⟨k, rfl⟩
    exact convexHull_prefix_range_subset v k (hy k)
  have hx_bounded : Bornology.IsBounded (Set.range x) := hconv.subset hx_subset
  have hy_bounded : Bornology.IsBounded (Set.range y) := hconv.subset hy_subset
  exact (hv.union hx_bounded).union hy_bounded

/-- If `x k` and `y k` lie in the convex hull of `v 0, ..., v k` and the squared distances
from `v k` to `xStar` are at most `2 * D` for every `k`, then the union of the three ranges
is bounded. -/
theorem isBounded_union_range_of_prefix_convexHull_of_sqDist_le
    (xStar : E) (D : ℝ) (v x y : ℕ → E)
    (hx : ∀ k, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
    (hy : ∀ k, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
    (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D) :
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y) :=
  isBounded_union_range_of_prefix_convexHull v x y hx hy
    (Metric.isBounded_range_of_norm_sub_sq_le xStar D v hv)

end ReasLib.Analysis.Convex
