/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flow-cover inequalities for a single node

A flow cover is a set of arcs whose capacities sum to more than the shared budget.
Its inequality bounds cover flow plus a penalty for each inactive cover arc by that
budget. The penalty is the positive part of the arc capacity minus the cover excess.
The module proves validity on the single-node flow set and its convex hull, describes
the tight face, and expresses the inequality in terms of normalized slacks.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 7.
-/

public section

open scoped BigOperators

variable {n : ℕ}

/-- The single-node flow set
`T = {(x,y) ∈ {0,1}^n × ℝ^n_+ | ∑ j, y_j ≤ b, y_j ≤ a_j x_j for all j}`. -/
@[expose] def single_node_flow_set
    (a : Fin n → ℝ) (b : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    (∀ j, p.1 j = 0 ∨ p.1 j = 1) ∧
      (∀ j, 0 ≤ p.2 j) ∧
        (∑ j, p.2 j ≤ b) ∧
          ∀ j, p.2 j ≤ a j * p.1 j}

/-- Membership in `single_node_flow_set a b` is exactly the binary, nonnegativity, capacity, and
upper-bound system defining the single-node flow set. -/
theorem mem_single_node_flow_set_iff
    (a : Fin n → ℝ) (b : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ single_node_flow_set a b ↔
      (∀ j, p.1 j = 0 ∨ p.1 j = 1) ∧
        (∀ j, 0 ≤ p.2 j) ∧
          (∑ j, p.2 j ≤ b) ∧
            ∀ j, p.2 j ≤ a j * p.1 j :=
  Iff.rfl

/-- A flow cover for the single-node flow set is a subset whose total capacity exceeds `b`. -/
@[expose] def IsFlowCover
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) : Prop :=
  b < ∑ j ∈ C, a j

/-- `IsFlowCover a b C` unfolds to the strict inequality `b < ∑ j ∈ C, a_j`. -/
theorem isFlowCover_iff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    IsFlowCover a b C ↔ b < (∑ j ∈ C, a j) :=
  Iff.rfl

/-- A finite set is a flow cover if its total capacity strictly exceeds the budget. -/
theorem IsFlowCover.of_sum_gt_budget
    {a : Fin n → ℝ} {b : ℝ} {C : Finset (Fin n)} (h : b < ∑ j ∈ C, a j) :
    IsFlowCover a b C :=
  (isFlowCover_iff a b C).mpr h

/-- The total capacity on a flow cover `C` is strictly larger than the single-node budget. -/
theorem IsFlowCover.sum_gt_budget
    {a : Fin n → ℝ} {b : ℝ} {C : Finset (Fin n)} (hC : IsFlowCover a b C) :
    b < ∑ j ∈ C, a j :=
  (isFlowCover_iff a b C).mp hC

/-- A flow cover is nonempty whenever the right-hand side is nonnegative. -/
theorem flow_cover_nonempty
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (hb_nonneg : 0 ≤ b)
    (hC : IsFlowCover a b C) :
    C.Nonempty := by
  by_contra hCempty
  have hEmpty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCempty
  have hlt : b < 0 := by
    simpa [hEmpty] using IsFlowCover.sum_gt_budget hC
  exact (not_lt_of_ge hb_nonneg) hlt

/-- The excess `λ = ∑_{j ∈ C} a_j - b` associated with the flow cover `C`. -/
@[expose] def flow_cover_excess
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ j ∈ C, a j) - b

/-- The flow-cover excess is definitionally the total cover capacity minus `b`. -/
theorem flow_cover_excess_eq_sum_sub
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    flow_cover_excess a b C = (∑ j ∈ C, a j) - b :=
  rfl

/-- A flow cover has strictly positive excess. -/
theorem flow_cover_excess_pos
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (hC : IsFlowCover a b C) :
    0 < flow_cover_excess a b C := by
  rw [flow_cover_excess_eq_sum_sub]
  linarith [IsFlowCover.sum_gt_budget hC]

/-- The left-hand side of the flow cover inequality attached to `C` evaluated at `(x,y)`. -/
@[expose] def flow_cover_value
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ j ∈ C, p.2 j) +
    ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)

/-- `flow_cover_value a b C p` expands to the explicit left-hand side of the flow cover
inequality defined by `C`. -/
theorem flow_cover_value_eq
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_value a b C p =
      (∑ j ∈ C, p.2 j) +
        ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j) :=
  rfl

/-- For positive flow-cover excess, the flow-cover bound at `p` is equivalent to a lower
bound of one on the sum of the capped selector slacks and the capacity slacks, both
normalized by the excess. -/
lemma flow_cover_value_le_iff_normalized_slack
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    (hlam : 0 < flow_cover_excess a b C) :
    flow_cover_value a b C p ≤ b ↔
      1 ≤
        (∑ j ∈ C,
            (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
              (1 - p.1 j)) +
          ∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j) := by
  have hmin_add_max (j : Fin n) :
      min (a j) (flow_cover_excess a b C) +
          max (a j - flow_cover_excess a b C) 0 =
        a j := by
    -- Split at the excess to identify the complementary `min` and `max` terms.
    rcases le_total (a j) (flow_cover_excess a b C) with haj | haj
    · rw [min_eq_left haj, max_eq_right (sub_nonpos.mpr haj)]
      ring
    · rw [min_eq_right haj, max_eq_left (sub_nonneg.mpr haj)]
      ring
  have hflow_sum :
      flow_cover_value a b C p =
        ∑ j ∈ C,
          (p.2 j +
            max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)) := by
    -- Put both parts of the flow-cover left-hand side under one finite sum.
    rw [flow_cover_value_eq, Finset.sum_add_distrib]
  have hslack_sum :
      (∑ j ∈ C,
          min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
          ∑ j ∈ C, (a j * p.1 j - p.2 j) =
        ∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) * (1 - p.1 j) +
            (a j * p.1 j - p.2 j)) := by
    -- Likewise, collect the two unnormalized slack blocks pointwise.
    rw [Finset.sum_add_distrib]
  have hbalance :
      flow_cover_value a b C p +
          ((∑ j ∈ C,
              min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
            ∑ j ∈ C, (a j * p.1 j - p.2 j)) =
        ∑ j ∈ C, a j := by
    -- At each cover index, the flow term and the two slacks add back to the capacity.
    rw [hflow_sum, hslack_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    calc
      p.2 j + max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j) +
            (min (a j) (flow_cover_excess a b C) * (1 - p.1 j) +
              (a j * p.1 j - p.2 j)) =
          (min (a j) (flow_cover_excess a b C) +
              max (a j - flow_cover_excess a b C) 0) +
            (a j -
                (min (a j) (flow_cover_excess a b C) +
                  max (a j - flow_cover_excess a b C) 0)) * p.1 j := by
        ring
      _ = a j := by rw [hmin_add_max j]; ring
  have hnormalized_first :
      (∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
            (1 - p.1 j)) =
        (∑ j ∈ C,
            min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) /
          flow_cover_excess a b C := by
    -- Division by the fixed excess commutes with the first finite sum.
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hnormalized_second :
      (∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j)) =
        (∑ j ∈ C, (a j * p.1 j - p.2 j)) / flow_cover_excess a b C := by
    -- The continuous slack block has the same common denominator.
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hnormalized :
      (∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
            (1 - p.1 j)) +
          ∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j) =
        ((∑ j ∈ C,
            min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
          ∑ j ∈ C, (a j * p.1 j - p.2 j)) /
            flow_cover_excess a b C := by
    -- Pull the common reciprocal of the positive excess outside both finite sums.
    rw [hnormalized_first, hnormalized_second, add_div]
  have hflow_iff :
      flow_cover_value a b C p ≤ b ↔
        flow_cover_excess a b C ≤
          (∑ j ∈ C,
              min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
            ∑ j ∈ C, (a j * p.1 j - p.2 j) := by
    -- The balance identity and `lambda = sum a - b` move the inequality to total slack.
    have hexcess : flow_cover_excess a b C = (∑ j ∈ C, a j) - b :=
      flow_cover_excess_eq_sum_sub a b C
    constructor <;> intro h <;> linarith [hbalance, hexcess]
  -- Positive division converts the unnormalized lower bound by `lambda` into right-hand side one.
  rw [hflow_iff, hnormalized, le_div_iff₀ hlam]
  ring_nf

/-- The equality locus in the convex hull of the single-node flow set where the
flow-cover value for `C` equals the budget `b`. -/
@[expose] def flow_cover_face
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    p ∈ convexHull ℝ (single_node_flow_set a b) ∧
      flow_cover_value a b C p = b}

/-- Membership in `flow_cover_face a b C` means lying in `conv(T)` and meeting the flow cover
inequality at equality. -/
theorem mem_flow_cover_face_iff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ flow_cover_face a b C ↔
      p ∈ convexHull ℝ (single_node_flow_set a b) ∧
        flow_cover_value a b C p = b :=
  Iff.rfl

/-- For nonnegative `u` and `v` and positive excess `λ`, the sum of their
positive-part penalties is at most the positive-part penalty of `u + v`. -/
private lemma maxSubExcess_add_le
    {u v lam : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hlam : 0 < lam) :
    max (u - lam) 0 + max (v - lam) 0 ≤ max (u + v - lam) 0 := by
  -- Split by whether each term already falls below the positive-part threshold `λ`.
  by_cases hu_le : u ≤ lam
  · by_cases hv_le : v ≤ lam
    · have hu_max : max (u - lam) 0 = 0 := by
        rw [max_eq_right]
        linarith
      have hv_max : max (v - lam) 0 = 0 := by
        rw [max_eq_right]
        linarith
      rw [hu_max, hv_max]
      simp
    · have hu_max : max (u - lam) 0 = 0 := by
        rw [max_eq_right]
        linarith
      have hv_nonneg : 0 ≤ v - lam := by
        linarith
      have huv_nonneg : 0 ≤ u + v - lam := by
        linarith
      rw [hu_max, max_eq_left hv_nonneg, max_eq_left huv_nonneg]
      linarith
  · by_cases hv_le : v ≤ lam
    · have hv_max : max (v - lam) 0 = 0 := by
        rw [max_eq_right]
        linarith
      have hu_nonneg : 0 ≤ u - lam := by
        linarith
      have huv_nonneg : 0 ≤ u + v - lam := by
        linarith
      rw [hv_max, max_eq_left hu_nonneg, max_eq_left huv_nonneg]
      linarith
    · have hu_nonneg : 0 ≤ u - lam := by
        linarith
      have hv_nonneg : 0 ≤ v - lam := by
        linarith
      have huv_nonneg : 0 ≤ u + v - lam := by
        linarith
      rw [max_eq_left hu_nonneg, max_eq_left hv_nonneg, max_eq_left huv_nonneg]
      linarith

/-- For nonnegative capacities and `lam > 0`, the sum of the positive parts of
`a j - lam` over `M` is at most the positive part of the total capacity of `M` minus `lam`. -/
lemma coverPenalty_le_missingGap
    (a : Fin n → ℝ) (lam : ℝ) (M : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hlam : 0 < lam) :
    (∑ j ∈ M, max (a j - lam) 0) ≤ max ((∑ j ∈ M, a j) - lam) 0 := by
  induction M using Finset.induction_on with
  | empty =>
      -- The empty missing set contributes no penalty.
      simp
  | @insert j M hj ih =>
      have hsum_nonneg : 0 ≤ ∑ k ∈ M, a k := by
        exact Finset.sum_nonneg (fun k hk ↦ ha_nonneg k)
      -- Add the new missing item and use the two-term positive-part bound.
      calc
        ((insert j M : Finset (Fin n))).sum (fun k ↦ max (a k - lam) 0)
            = max (a j - lam) 0 + ∑ k ∈ M, max (a k - lam) 0 := by
                simp [hj]
        _ ≤ max (a j - lam) 0 + max ((∑ k ∈ M, a k) - lam) 0 := by
              gcongr
        _ ≤ max ((a j + ∑ k ∈ M, a k) - lam) 0 := by
              exact maxSubExcess_add_le (ha_nonneg j) hsum_nonneg hlam
        _ = max (((insert j M : Finset (Fin n))).sum a - lam) 0 := by
              simp [hj]

/-- The supporting weight at index `j` is the positive part of `a j - flow_cover_excess a b C`. -/
@[expose] def flowCoverSupportCoeff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ max (a j - flow_cover_excess a b C) 0

/-- The canonical support functional for the flow-cover inequality is
additive. -/
private theorem flowCoverSupportLinearMap_map_add
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (q r : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∑ j ∈ C, (q + r).2 j) -
        ∑ j ∈ C, flowCoverSupportCoeff a b C j * (q + r).1 j =
      ((∑ j ∈ C, q.2 j) - ∑ j ∈ C, flowCoverSupportCoeff a b C j * q.1 j) +
        ((∑ j ∈ C, r.2 j) - ∑ j ∈ C, flowCoverSupportCoeff a b C j * r.1 j) := by
  -- Expand the product-space addition and regroup the two sums.
  simp [flowCoverSupportCoeff, Finset.sum_add_distrib, sub_eq_add_neg, mul_add, add_comm,
    add_left_comm, add_assoc]

/-- The canonical support functional for the flow-cover inequality is
homogeneous. -/
private theorem flowCoverSupportLinearMap_map_smul
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (t : ℝ) (q : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∑ j ∈ C, (t • q).2 j) -
        ∑ j ∈ C, flowCoverSupportCoeff a b C j * (t • q).1 j =
      t * ((∑ j ∈ C, q.2 j) - ∑ j ∈ C, flowCoverSupportCoeff a b C j * q.1 j) := by
  -- Pull the scalar through both sums and then factor it out.
  calc
    (∑ j ∈ C, (t • q).2 j) -
        ∑ j ∈ C, flowCoverSupportCoeff a b C j * (t • q).1 j
      = (∑ j ∈ C, t * q.2 j) -
          ∑ j ∈ C, t * (flowCoverSupportCoeff a b C j * q.1 j) := by
            simp [flowCoverSupportCoeff, Pi.smul_apply, mul_left_comm]
    _ = t * (∑ j ∈ C, q.2 j) - t * ∑ j ∈ C, flowCoverSupportCoeff a b C j * q.1 j := by
          simp [Finset.mul_sum, sub_eq_add_neg]
    _ = t * ((∑ j ∈ C, q.2 j) - ∑ j ∈ C, flowCoverSupportCoeff a b C j * q.1 j) := by
          ring

/-- The linear part of the flow-cover value is the cover-flow sum minus the
support-weighted selector sum on the cover. -/
@[expose] def flowCoverSupportLinearMap
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  { toFun := fun q ↦ (∑ j ∈ C, q.2 j) - ∑ j ∈ C, flowCoverSupportCoeff a b C j * q.1 j
    map_add' := by exact flowCoverSupportLinearMap_map_add a b C
    map_smul' := by exact flowCoverSupportLinearMap_map_smul a b C }

/-- `flow_cover_value` is an affine functional whose linear part is the
cover-flow sum minus the weighted `x`-coordinates on the cover. -/
theorem flow_cover_value_eq_linear_part_add_constant
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_value a b C p =
      ((∑ j ∈ C, p.2 j) -
          ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * p.1 j) +
        ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 := by
  -- Expand the penalty term into a constant part minus the weighted `x`-contribution.
  rw [flow_cover_value_eq]
  calc
    (∑ j ∈ C, p.2 j) +
        ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)
      = (∑ j ∈ C, p.2 j) +
          ((∑ j ∈ C, max (a j - flow_cover_excess a b C) 0) -
            ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * p.1 j) := by
              congr 1
              calc
                ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)
                    = ∑ j ∈ C,
                        (max (a j - flow_cover_excess a b C) 0 -
                          max (a j - flow_cover_excess a b C) 0 * p.1 j) := by
                            refine Finset.sum_congr rfl ?_
                            intro j hj
                            ring
                _ = (∑ j ∈ C, max (a j - flow_cover_excess a b C) 0) -
                      ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * p.1 j := by
                        rw [Finset.sum_sub_distrib]
    _ =
        ((∑ j ∈ C, p.2 j) -
            ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * p.1 j) +
          ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 := by
            ring

/-- For nonnegative capacities and a flow cover `C`, the flow-cover inequality with excess
`λ = ∑_{j ∈ C} a_j - b` is valid for the single-node flow set. -/
theorem single_node_flow_cover_inequality_valid
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ single_node_flow_set a b) :
    flow_cover_value a b C p ≤ b := by
  rcases (mem_single_node_flow_set_iff a b p).mp hp with ⟨hx_bin, hy_nonneg, hsum, hcap⟩
  let lam : ℝ := flow_cover_excess a b C
  let M : Finset (Fin n) := C.filter (fun j ↦ p.1 j = 0)
  have hlam : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hpenalty_eq :
      ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) =
        ∑ j ∈ M, max (a j - lam) 0 := by
    -- Binary coordinates collapse the penalty to the missing-cover subset.
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rcases hx_bin j with hzero | hone
    · simp [hzero]
    · simp [hone]
  have hweighted_eq :
      ∑ j ∈ C, a j * p.1 j = (∑ j ∈ C, a j) - ∑ j ∈ M, a j := by
    have hsplit :
        C.sum a = M.sum a + (C.filter (fun j ↦ p.1 j ≠ 0)).sum a := by
      simpa [M, add_comm, add_left_comm, add_assoc] using
        (Finset.sum_filter_add_sum_filter_not (s := C) (p := fun j ↦ p.1 j = 0) a).symm
    calc
      ∑ j ∈ C, a j * p.1 j = (C.filter (fun j ↦ p.1 j ≠ 0)).sum a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro j hj
        rcases hx_bin j with hzero | hone
        · simp [hzero]
        · simp [hone]
      _ = C.sum a - M.sum a := by
        linarith
  have hflow_le_gap :
      ∑ j ∈ C, p.2 j ≤ b - max ((∑ j ∈ M, a j) - lam) 0 := by
    have hcover_bound :
        ∑ j ∈ C, p.2 j ≤ b - ((∑ j ∈ M, a j) - lam) := by
      calc
        ∑ j ∈ C, p.2 j ≤ ∑ j ∈ C, a j * p.1 j := by
          exact Finset.sum_le_sum (fun j hj ↦ hcap j)
        _ = (∑ j ∈ C, a j) - ∑ j ∈ M, a j := hweighted_eq
        _ = b - ((∑ j ∈ M, a j) - lam) := by
          dsimp [lam]
          rw [flow_cover_excess_eq_sum_sub]
          ring
    by_cases hgap_nonneg : 0 ≤ (∑ j ∈ M, a j) - lam
    · rw [max_eq_left hgap_nonneg]
      exact hcover_bound
    · rw [max_eq_right]
      · have hsum_cover : ∑ j ∈ C, p.2 j ≤ b := by
          calc
            ∑ j ∈ C, p.2 j ≤ ∑ j, p.2 j := by
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (by intro j hj; simp)
                (fun j _ _ ↦ hy_nonneg j)
            _ ≤ b := hsum
        simpa using hsum_cover
      · linarith
  have hpenalty_le :
      ∑ j ∈ M, max (a j - lam) 0 ≤ max ((∑ j ∈ M, a j) - lam) 0 :=
    coverPenalty_le_missingGap a lam M ha_nonneg hlam
  -- Combine the flow bound and the penalty bound on the missing-cover set.
  rw [flow_cover_value_eq, hpenalty_eq]
  linarith

/-- For nonnegative capacities and a flow cover, the flow-cover value is at
most the budget throughout the convex hull of the single-node flow set. -/
theorem flow_cover_value_le_of_mem_convexHull
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ convexHull ℝ (single_node_flow_set a b)) :
    flow_cover_value a b C p ≤ b := by
  let coeff : Fin n → ℝ := flowCoverSupportCoeff a b C
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ := flowCoverSupportLinearMap a b C
  let δ : ℝ := b - ∑ j ∈ C, coeff j
  let H : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {q | L q ≤ δ}
  have hvalue_split :
      ∀ q : (Fin n → ℝ) × (Fin n → ℝ),
        flow_cover_value a b C q = L q + ∑ j ∈ C, coeff j := by
    intro q
    simpa [L, coeff, flowCoverSupportLinearMap, flowCoverSupportCoeff] using
      flow_cover_value_eq_linear_part_add_constant a b C q
  have hconvex : Convex ℝ H := by
    -- The valid region is a linear halfspace after separating the constant term.
    simpa [H, L] using convex_halfSpace_le L.isLinear δ
  have hsubset : single_node_flow_set a b ⊆ H := by
    intro q hq
    have hvalid :=
      single_node_flow_cover_inequality_valid a b C ha_nonneg hC hq
    have hsplit := hvalue_split q
    dsimp [H, δ]
    linarith
  have hp_mem : p ∈ H := convexHull_min hsubset hconvex hp
  have hsplit := hvalue_split p
  dsimp [H, δ] at hp_mem
  linarith

/-- `flow_cover_value` only depends on the coordinates indexed by the
cover `C`. -/
theorem flowCoverValue_eq_of_coverCoordinateAgreement
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {p q : (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ∀ j ∈ C, p.1 j = q.1 j)
    (hy : ∀ j ∈ C, p.2 j = q.2 j) :
    flow_cover_value a b C p = flow_cover_value a b C q := by
  have hsum_y : ∑ j ∈ C, p.2 j = ∑ j ∈ C, q.2 j :=
    Finset.sum_congr rfl (fun j hj ↦ hy j hj)
  have hsum_x :
      ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j) =
        ∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - q.1 j) :=
    Finset.sum_congr rfl (fun j hj ↦ by rw [hx j hj])
  -- Both sums in the face functional only inspect cover coordinates.
  rw [flow_cover_value_eq, flow_cover_value_eq, hsum_y, hsum_x]

/-- If total cover capacity is `b + λ`, the computed flow-cover excess is `λ`. -/
theorem flow_cover_excess_eq_of_sum_eq_add
    (a : Fin n → ℝ) (b lam : ℝ) (C : Finset (Fin n))
    (hcover : C.sum a = b + lam) :
    flow_cover_excess a b C = lam := by
  rw [flow_cover_excess_eq_sum_sub, hcover, add_sub_cancel_left]

/-- If `C.sum a = b + lam`, the flow-cover value at `(x,y)` is the zero-lifted expression
`∑_{j ∈ C} y_j + ∑_{j ∈ C} (a_j - λ)^+ (1 - x_j)`. -/
theorem flow_cover_value_eq_zero_lifted_value
    (a : Fin n → ℝ) (b lam : ℝ) (C : Finset (Fin n))
    (hcover : C.sum a = b + lam)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_value a b C p =
      C.sum (fun j ↦ p.2 j) +
        C.sum (fun j ↦ max (a j - lam) 0 * (1 - p.1 j)) := by
  rw [flow_cover_value_eq, flow_cover_excess_eq_of_sum_eq_add a b lam C hcover]
