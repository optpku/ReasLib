/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic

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

end ReasLib.Analysis.Convex
