/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import ReasLib.Optimization.IntegerProgramming.Knapsack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knapsack cover inequalities from flow covers

The substitution `y j = a j * x j` embeds binary knapsack points in the
single-node flow set. For a minimal cover, its excess over capacity is
positive and is at most every weight in the cover. The flow-cover
inequality then simplifies to the usual bound that at most `|C| - 1`
items of the cover `C` can be selected.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 7.3.
-/

public section

open scoped BigOperators

variable {n : ℕ}

/-- The knapsack-cover excess is the real difference `λ = ∑_{j ∈ C} a_j - b`, given by
the single-node flow-cover excess after casting the natural weights and capacity to reals. -/
@[expose] abbrev knapsack_cover_excess
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n)) : ℝ :=
  flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C

/-- The knapsack-cover excess equals the flow-cover excess on the real casts of the
knapsack weights and capacity. -/
theorem knapsack_cover_excess_eq_flow_cover_excess
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n)) :
    knapsack_cover_excess a b C =
      flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C :=
  rfl

namespace IsMinimalKnapsackCover

/-- A minimal knapsack cover becomes a flow cover after coercing the weights and capacity to the
single-node flow-cover setting. -/
theorem toIsFlowCover
    {a : Fin n → ℕ} {b : ℕ} {C : Finset (Fin n)}
    (hC : IsMinimalKnapsackCover a b C) :
    IsFlowCover (fun i ↦ (a i : ℝ)) (b : ℝ) C := by
  apply IsFlowCover.of_sum_gt_budget
  exact_mod_cast hC.sum_gt_capacity

end IsMinimalKnapsackCover

/-- Substituting `y_j = a_j x_j` sends any binary knapsack point to the associated
single-node flow set. -/
theorem knapsack_point_mem_single_node_flow
    (a : Fin n → ℕ) (b : ℕ)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    (x, fun j ↦ (a j : ℝ) * x j) ∈
      single_node_flow_set (fun j ↦ (a j : ℝ)) (b : ℝ) := by
  rw [mem_single_node_flow_set_iff]
  rcases (mem_zero_one_knapsack_set_iff (fun i ↦ (a i : ℝ)) (b : ℝ) x).mp hx with
      ⟨hx_binary, hx_capacity⟩
  refine ⟨hx_binary, ?_, ?_, ?_⟩
  · -- Binary knapsack points make the substituted flow nonnegative coordinatewise.
    intro j
    rcases hx_binary j with hzero | hone
    · simp [hzero]
    · simp [hone]
  · -- The single-node capacity row is exactly the original knapsack inequality.
    simpa using hx_capacity
  · -- The upper bounds hold at equality after the substitution `y_j = a_j x_j`.
    intro j
    exact le_rfl

/-- For a minimal knapsack cover, each selected weight is at least the corresponding flow-cover
excess `λ = ∑_{j ∈ C} a_j - b`. -/
theorem minimal_knapsack_cover_excess_le_weight
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (j : Fin n) (hj : j ∈ C) :
    knapsack_cover_excess a b C ≤ a j := by
  -- Rewrite the full cover sum as the erased sum plus the selected weight.
  have hsum_le : C.sum a ≤ b + a j := by
    calc
      C.sum a = (C.erase j).sum a + a j := by
        rw [(Finset.sum_erase_add (s := C) (a := j) (f := a) hj).symm]
      _ ≤ b + a j := Nat.add_le_add_right (hC.erase_sum_le j hj) (a j)
  have hsum_le_real : (∑ i ∈ C, (a i : ℝ)) ≤ (b : ℝ) + a j := by
    exact_mod_cast hsum_le
  -- Rearranging gives the desired comparison between the excess and `a_j`.
  rw [knapsack_cover_excess_eq_flow_cover_excess, flow_cover_excess_eq_sum_sub]
  linarith

/-- If `C` is a minimal cover for the binary knapsack set
`K = {x ∈ {0,1}^n | ∑ j, a_j x_j ≤ b}`, substituting `y_j = a_j x_j` in the flow-cover
inequality yields `∑_{j ∈ C} a_j x_j + ∑_{j ∈ C} (a_j - λ) (1 - x_j) ≤ b` for every
`x ∈ K`, where `λ = ∑_{j ∈ C} a_j - b`. -/
theorem knapsack_flow_cover_inequality_valid
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦
          (a j - knapsack_cover_excess a b C) * (1 - x j)) ≤
      b := by
  -- Move the knapsack point onto the single-node flow face given by the substitution.
  have hPoint : (x, fun j ↦ (a j : ℝ) * x j) ∈
      single_node_flow_set (fun j ↦ (a j : ℝ)) (b : ℝ) :=
    knapsack_point_mem_single_node_flow a b x hx
  have hFlow :
      flow_cover_value (fun i ↦ (a i : ℝ)) (b : ℝ) C
        (x, fun j ↦ (a j : ℝ) * x j) ≤ b := by
    -- Apply the valid flow-cover inequality to the substituted point.
    exact single_node_flow_cover_inequality_valid
      (a := fun i ↦ (a i : ℝ))
      (b := (b : ℝ))
      (C := C)
      (ha_nonneg := fun i ↦ by
        have hnonneg : (0 : ℝ) ≤ (a i : ℝ) := by
          exact_mod_cast Nat.zero_le (a i)
        exact hnonneg)
      (hC := hC.toIsFlowCover)
      (p := (x, fun j ↦ (a j : ℝ) * x j))
      hPoint
  rw [flow_cover_value_eq, ← knapsack_cover_excess_eq_flow_cover_excess a b C] at hFlow
  -- Minimality makes every coefficient `a_j - λ` nonnegative, so the `max` terms disappear.
  have hMaxSum :
      (∑ j ∈ C, max ((a j : ℝ) - knapsack_cover_excess a b C) 0 * (1 - x j)) =
        C.sum (fun j ↦ (a j - knapsack_cover_excess a b C) * (1 - x j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hcoeff : 0 ≤ (a j : ℝ) - knapsack_cover_excess a b C := by
      exact sub_nonneg.mpr (minimal_knapsack_cover_excess_le_weight a b C hC j hj)
    simp [max_eq_left hcoeff]
  rw [hMaxSum] at hFlow
  simpa using hFlow

/-- For any real vector `x`, the specialized flow-cover left-hand side equals the
capacity plus the cover excess times the cover gap `∑_{j ∈ C} x_j - (|C| - 1)`. -/
theorem knapsack_flow_cover_lhs_eq_capacity_add_excess_gap
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (x : Fin n → ℝ) :
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦
          (a j - knapsack_cover_excess a b C) * (1 - x j)) =
      (b : ℝ) + knapsack_cover_excess a b C * (C.sum x - cover_inequality_rhs C) := by
  let lam : ℝ := knapsack_cover_excess a b C
  have hsum :
      (∑ j ∈ C, (a j : ℝ)) = (b : ℝ) + lam := by
    -- Rewrite the excess to the defining sum-minus-capacity form.
    rw [show lam = flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C by
      rfl]
    rw [flow_cover_excess_eq_sum_sub]
    ring
  -- First merge the two sums so each cover index contributes a single affine term.
  calc
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦ (a j - knapsack_cover_excess a b C) * (1 - x j))
      = C.sum (fun j ↦ a j * x j) +
          C.sum (fun j ↦ (a j - lam) * (1 - x j)) := by
          simp [lam]
    _ = C.sum (fun j ↦ (a j : ℝ) * x j + (((a j : ℝ) - lam) * (1 - x j))) := by
          rw [← Finset.sum_add_distrib]
    _ = C.sum (fun j ↦ ((a j : ℝ) - lam) + lam * x j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = (∑ j ∈ C, ((a j : ℝ) - lam)) + ∑ j ∈ C, lam * x j := by
          rw [Finset.sum_add_distrib]
    _ = ((∑ j ∈ C, (a j : ℝ)) - (C.card : ℝ) * lam) + lam * C.sum x := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
          simp
    _ = ((b : ℝ) + lam - (C.card : ℝ) * lam) + lam * C.sum x := by
          rw [hsum]
    _ = (b : ℝ) + lam * (C.sum x - cover_inequality_rhs C) := by
          rw [cover_inequality_rhs_eq]
          ring

/-- A minimal knapsack cover has strictly positive excess `∑_{j ∈ C} a_j - b`. -/
theorem minimal_knapsack_cover_excess_pos
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C) :
    0 < knapsack_cover_excess a b C :=
  flow_cover_excess_pos (fun i ↦ (a i : ℝ)) (b : ℝ) C hC.toIsFlowCover

/-- For a minimal knapsack cover `C`, the specialized flow-cover inequality yields the
usual cover inequality `∑_{j ∈ C} x_j ≤ |C| - 1` for every feasible binary knapsack point. -/
theorem knapsack_cover_inequality_of_flow_cover
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    C.sum x ≤ cover_inequality_rhs C := by
  have hSpecial := knapsack_flow_cover_inequality_valid a b C hC x hx
  rw [knapsack_flow_cover_lhs_eq_capacity_add_excess_gap a b C x] at hSpecial
  by_contra hCover
  -- A strict violation of the cover inequality makes the excess term strictly positive.
  have hGap : 0 < C.sum x - cover_inequality_rhs C := by
    exact sub_pos.mpr (lt_of_not_ge hCover)
  have hExcess :
      0 < knapsack_cover_excess a b C * (C.sum x - cover_inequality_rhs C) := by
    exact mul_pos (minimal_knapsack_cover_excess_pos a b C hC) hGap
  linarith
