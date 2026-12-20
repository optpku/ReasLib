/-
Project repository: https://github.com/optpku/ReasLib
-/


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-!
# Greedy projection for convex feasibility

Starting at a prescribed point in a real Hilbert space, each iterate is the metric
projection of its predecessor onto a selected member of a finite family of nonempty
closed convex sets. An admissible selection rule chooses a set whose distance from
the current point is maximal among the sets in the family, with ties allowed.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

noncomputable section

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/-- For a finite family of nonempty closed convex sets and a supplied index-selection rule,
the projection sequence starts at `x0` and projects each iterate onto the selected set. -/
def greedy_projection_method (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k
      let ik := i k xk
      metricProjection (S ik) (hS_nonempty ik) (hS_closed ik) (hS_convex ik) xk

/-- An index-selection rule is admissible for the greedy projection method when, at each current
iterate `x^k`, the selected index `i_k` attains the maximum of the distance profile
`j ↦ infDist x^k (S j)` over the finite family of sets. -/
def greedy_projection_method_is_admissible (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) : Prop :=
  ∀ k,
    let xk := greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k
    ∀ j : Fin m, infDist xk (S j) ≤ infDist xk (S (i k xk))

/-- The greedy-projection sequence starts at the prescribed initial point. -/
theorem greedy_projection_method_zero (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) :
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 0 = x0 := by
  rfl

/-- One step of the greedy projection method projects the current iterate onto the set selected by
the supplied index-selection rule. -/
theorem greedy_projection_method_succ (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) (k : ℕ) :
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 (k + 1) =
      metricProjection
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_nonempty (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_closed (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_convex (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k) := by
  rfl

/-- Under the admissibility condition, the selected set at iteration `k` has distance from the
current iterate at least as large as every other set in the family. -/
theorem greedy_projection_method_selected_set_farthest
    {S : Fin m → Set E} {hS_nonempty : ∀ j, (S j).Nonempty}
    {hS_closed : ∀ j, IsClosed (S j)} {hS_convex : ∀ j, Convex ℝ (S j)}
    {i : ℕ → E → Fin m} {x0 : E}
    (h : greedy_projection_method_is_admissible S hS_nonempty hS_closed hS_convex i x0)
    (k : ℕ) (j : Fin m) :
    infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k) (S j) ≤
      infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k))) := by
  simpa [greedy_projection_method_is_admissible] using h k j

end
