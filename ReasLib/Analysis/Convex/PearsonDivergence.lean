/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint convexity of the Pearson divergence

For vectors `x` and `y` in finite real coordinates, the Pearson divergence
is the sum of `(xᵢ - yᵢ)² / yᵢ` when every `yᵢ` is positive, and is `⊤`
otherwise. Each summand on that domain is the perspective of the scalar
function `t ↦ |t - 1|²`. The finite coordinate perspective sum yields a
convex real-height epigraph in the pair `(x, y)`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The Pearson divergence on the canonical `Fin N → ℝ` model of `ℝ^N × ℝ^N`, given by the
formula `∑ i |x i - y i|^2 / y i` on the positive orthant of the second variable and by
`+∞` otherwise. -/
noncomputable def pearsonDivergence (N : ℕ) : ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  fun p ↦
    if ∀ i, 0 < p.2 i then
      ∑ i, ((|p.1 i - p.2 i| ^ 2 / p.2 i : ℝ) : EReal)
    else
      ⊤

-- Proof sketch: unfold `pearsonDivergence` and simplify the positive branch of the defining `if`
-- using the hypothesis that every coordinate of `y` is positive.
/-- On the positive orthant of the second variable, the Pearson divergence is the finite sum
`∑ i |x i - y i|^2 / y i`. -/
theorem pearsonDivergence_apply_of_pos (N : ℕ) (x y : Fin N → ℝ) (hy : ∀ i, 0 < y i) :
    pearsonDivergence N (x, y) =
      ∑ i, ((|x i - y i| ^ 2 / y i : ℝ) : EReal) := by
  -- Unfold the definition and select the positive branch of the defining `if`.
  simp [pearsonDivergence, hy]

/-- The scalar seed `t ↦ |t - 1|^2` has convex real-height epigraph. -/
private theorem convex_realEpigraph_pearson_seed :
    Convex ℝ (realEpigraph (fun t : ℝ ↦ ((|t - 1| ^ 2 : ℝ) : EReal))) := by
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph] at hp hq
  have hp' : |x - 1| ^ 2 ≤ ξ := EReal.coe_le_coe_iff.mp hp
  have hq' : |y - 1| ^ 2 ≤ η := EReal.coe_le_coe_iff.mp hq
  have hseed_sq : (a * x + b * y - 1) ^ 2 ≤ a * (x - 1) ^ 2 + b * (y - 1) ^ 2 := by
    -- The quadratic Jensen gap factors as `a * b * (x - y)^2`, which is nonnegative.
    have hidentity :
        a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
          a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by
        linarith
      subst b
      ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by
      exact mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x - y))
    nlinarith [hidentity, hnonneg]
  have hseed : |a * x + b * y - 1| ^ 2 ≤ a * |x - 1| ^ 2 + b * |y - 1| ^ 2 := by
    -- Replace the square by the square of the absolute value to match the displayed seed.
    simpa only [sq_abs] using hseed_sq
  have hheight : a * |x - 1| ^ 2 + b * |y - 1| ^ 2 ≤ a * ξ + b * η := by
    -- The endpoint epigraph bounds scale and add because the coefficients are nonnegative.
    exact add_le_add (mul_le_mul_of_nonneg_left hp' ha.le) (mul_le_mul_of_nonneg_left hq' hb.le)
  -- Combine scalar convexity of the seed with the endpoint height bounds at the barycenter.
  change (a * x + b * y, a * ξ + b * η) ∈
    realEpigraph (fun t : ℝ ↦ ((|t - 1| ^ 2 : ℝ) : EReal))
  rw [mem_realEpigraph]
  exact EReal.coe_le_coe_iff.mpr
    (show |a * x + b * y - 1| ^ 2 ≤ a * ξ + b * η from hseed.trans hheight)

-- Proof sketch: on the positive orthant, use `y i * |x i / y i - 1|^2 = |x i - y i|^2 / y i`
-- coordinatewise; outside the positive orthant both functions are `⊤` by definition.
/-- The Pearson divergence is the coordinate-perspective sum attached to the scalar function
`t ↦ |t - 1|^2`. -/
theorem pearsonDivergence_eq_coordinatePerspectiveSum (N : ℕ) :
    pearsonDivergence N =
      coordinatePerspectiveSum (Fin N) (fun t ↦ ((|t - 1| ^ 2 : ℝ) : EReal)) := by
  funext p
  rcases p with ⟨x, y⟩
  by_cases hy : ∀ i, 0 < y i
  · -- On the positive orthant, both functions reduce to explicit finite sums with the same
    -- coordinate formula.
    rw [pearsonDivergence_apply_of_pos N x y hy]
    rw [coordinatePerspectiveSum_apply_of_pos (Fin N)
      (fun t ↦ ((|t - 1| ^ 2 : ℝ) : EReal)) x y hy]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hcoord : y i * |x i / y i - 1| ^ 2 = |x i - y i| ^ 2 / y i := by
      -- Rewrite the perspective argument as a single quotient and then clear the positive
      -- denominator.
      have hdiv : x i / y i - 1 = (x i - y i) / y i := by
        field_simp [(hy i).ne']
      rw [hdiv, abs_div, abs_of_pos (hy i)]
      field_simp [(hy i).ne']
    rw [← EReal.coe_mul]
    exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hcoord.symm
  · -- If one coordinate of `y` is nonpositive, both definitions are immediately `+∞`.
    simp [pearsonDivergence, coordinatePerspectiveSum, hy]

/-- The Pearson divergence on pairs of real vectors indexed by `Fin N` has a jointly convex
real-height epigraph. It equals `∑ i, |x i - y i|^2 / y i` when all coordinates of `y`
are strictly positive and `+∞` otherwise. -/
theorem convex_realEpigraph_pearsonDivergence (N : ℕ) :
    Convex ℝ (realEpigraph (pearsonDivergence N)) := by
  rw [pearsonDivergence_eq_coordinatePerspectiveSum]
  -- The squared-distance generator is finite everywhere and has convex real-height epigraph.
  exact convex_coordinatePerspectiveSum (Fin N) (fun t ↦ ((|t - 1| ^ 2 : ℝ) : EReal))
    (fun t ↦ EReal.coe_ne_bot (|t - 1| ^ 2)) convex_realEpigraph_pearson_seed

end ERealFunction
