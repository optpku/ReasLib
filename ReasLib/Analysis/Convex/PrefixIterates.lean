/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BoundedHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convex hulls of iterate prefixes

Starting at `x₀ = v₀`, update `xₖ` toward `vₖ₊₁` with weight `2 / (k + 2)`.
Then `xₖ` and the interpolation `yₖ` between `xₖ` and `vₖ` with the same weight
lie in the convex hull of `v₀, …, vₖ`. A uniform squared-distance bound on the
`vₖ` gives boundedness of the union of all three sequences' ranges.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
-/

public section

namespace ReasLib.Analysis.Convex

universe u

section PrefixConvexHull

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [SeminormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The prefix range indexed by `Fin (k + 1)` embeds into the next
prefix range indexed by `Fin (k + 2)`. -/
private lemma prefixRange_subset_succPrefixRange
    (v : ℕ → E) (k : ℕ) :
    Set.range (fun i : Fin (k + 1) ↦ v i) ⊆
      Set.range (fun i : Fin (k + 2) ↦ v i) := by
  -- Reuse the same witness after enlarging the finite index set by one point.
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, rfl⟩

-- Proof sketch: argue by induction on `k`. The base case is `x₀ = v₀`, so `x₀` belongs to the
-- convex hull of the singleton prefix. For the step, use `hxsucc` to write `x_{k+1}` as a
-- convex combination of `x_k` and `v_{k+1}`, then enlarge the prefix from `v₀, ..., v_k` to
-- `v₀, ..., v_{k+1}`.
/-- Starting from `x₀ = v₀`, the successor update toward `v_{k+1}` with weight `2 / (k + 2)`
places every `x_k` in the convex hull of `v₀, ..., v_k`. -/
theorem x_mem_prefix_convexHull_of_update
    (x v : ℕ → E) (hx0 : x 0 = v 0)
    (hxsucc : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1)) :
    ∀ k : ℕ, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) := by
  intro k
  induction k with
  | zero =>
      -- The initial point is exactly the first prefix element.
      rw [hx0]
      exact subset_convexHull ℝ (Set.range (fun i : Fin 1 ↦ v i)) ⟨(0 : Fin 1), rfl⟩
  | succ k hk =>
      -- Move the induction hypothesis to the enlarged prefix, then use convexity of the hull.
      have hxk :
          x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 2) ↦ v i)) := by
        exact convexHull_mono (prefixRange_subset_succPrefixRange v k) hk
      have hvk :
          v (k + 1) ∈ convexHull ℝ (Set.range (fun i : Fin (k + 2) ↦ v i)) := by
        exact subset_convexHull ℝ (Set.range (fun i : Fin (k + 2) ↦ v i))
          ⟨⟨k + 1, Nat.lt_succ_self (k + 1)⟩, rfl⟩
      have hkpos : 0 < ((k : ℝ) + 2) := by
        positivity
      have hcoeff :
          2 / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · refine (div_le_one hkpos).2 ?_
          have hk_nonneg : (0 : ℝ) ≤ k := by
            positivity
          nlinarith
      -- Rewrite the update as a line-map evaluation and stay inside the convex hull.
      rw [hxsucc k]
      simpa [AffineMap.lineMap_apply_module] using
        (convex_convexHull ℝ (Set.range (fun i : Fin (k + 2) ↦ v i))).lineMap_mem
        hxk hvk hcoeff

-- Proof sketch: use `hy` to write `y_k` as a convex combination of `x_k` and `v_k`, then apply
-- `x_mem_prefix_convexHull_of_update` and the fact that `v_k` itself belongs to the same finite prefix hull.
/-- With `x₀ = v₀` and the successor update toward `v_{k+1}`, interpolating between
`x_k` and `v_k` with weight `2 / (k + 2)` gives `y_k` in the convex hull of `v₀, ..., v_k`. -/
theorem y_mem_prefix_convexHull_of_update
    (x y v : ℕ → E) (hx0 : x 0 = v 0)
    (hxsucc : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1))
    (hy : ∀ k : ℕ,
      y k = (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v k) :
    ∀ k : ℕ, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) := by
  intro k
  have hxk :
      x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) :=
    x_mem_prefix_convexHull_of_update x v hx0 hxsucc k
  have hvk :
      v k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) := by
    exact subset_convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i))
      ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
  have hkpos : 0 < ((k : ℝ) + 2) := by
    positivity
  have hcoeff :
      2 / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · refine (div_le_one hkpos).2 ?_
      have hk_nonneg : (0 : ℝ) ≤ k := by
        positivity
      nlinarith
  -- The interpolation formula is another line-map evaluation inside the same convex hull.
  rw [hy k]
  simpa [AffineMap.lineMap_apply_module] using
    (convex_convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i))).lineMap_mem
    hxk hvk hcoeff

-- Proof sketch: derive the prefix convex-hull membership of `x_k` and `y_k` from the update
-- rules, then use the squared-distance bound on the generating sequence.
/-- With `x₀ = v₀`, the successor and interpolation updates put `x_k` and `y_k` in the
convex hull of `v₀, ..., v_k`. If also `‖v_k - xStar‖² ≤ 2 * D` for every `k`, the union
of the ranges of `v`, `x`, and `y` is bounded. -/
theorem bounded_iterates_of_sqDist_bound
    (D : ℝ) (x y v : ℕ → E) (xStar : E) (hx0 : x 0 = v 0)
    (hxsucc : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1))
    (hy : ∀ k : ℕ,
      y k = (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v k)
    (hv : ∀ k : ℕ, ‖v k - xStar‖ ^ (2 : ℕ) ≤ 2 * D) :
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y) := by
  refine ReasLib.Analysis.Convex.isBounded_union_range_of_prefix_convexHull_of_sqDist_le
    xStar D v x y ?_ ?_ ?_
  · exact x_mem_prefix_convexHull_of_update x v hx0 hxsucc
  · exact y_mem_prefix_convexHull_of_update x y v hx0 hxsucc hy
  · simpa using hv

end PrefixConvexHull

end ReasLib.Analysis.Convex
