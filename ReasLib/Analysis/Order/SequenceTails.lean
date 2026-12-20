/-
Copyright (c) 2025 Yantao Li, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yantao Li, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite interval sums of sequence tails

For a nonnegative summable real sequence, finite interval sums are uniformly small once
the lower endpoint is large enough.
-/

public section

open Filter Topology

namespace Real

/-- For a nonnegative summable sequence and a positive scale `μ`, the scaled sum over
`[m, n]` is eventually smaller than `ε > 0` as `m` increases, uniformly for `n ≥ m`. -/
theorem eventually_mul_sum_Icc_lt_of_summable {f : ℕ → ℝ}
    (hf : Summable f) (hf_nonneg : ∀ k, 0 ≤ f k)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n ≥ m, μ * (∑ k ∈ Finset.Icc m n, f k) < ε := by
  have h_tail : ∀ᶠ m in atTop, (∑' k : ℕ, f (k + m)) < ε / μ :=
    (tendsto_order.mp (tendsto_sum_nat_add f)).2 _ (div_pos hε hμ)
  filter_upwards [h_tail] with m hm
  intro n hmn
  have h_shift : Summable (fun k => f (k + m)) := (summable_nat_add_iff m).2 hf
  have h_le : ∑ k ∈ Finset.Icc m n, f k ≤ ∑' k : ℕ, f (k + m) := by
    have h_interval :
        (Finset.Icc 0 (n - m)).map (addRightEmbedding m) = Finset.Icc m n := by
      simpa only [zero_add, Nat.sub_add_cancel hmn] using Finset.map_add_right_Icc 0 (n - m) m
    rw [← h_interval, Finset.sum_map]
    exact h_shift.sum_le_tsum _ fun k _ => hf_nonneg (k + m)
  calc
    _ ≤ μ * (∑' k : ℕ, f (k + m)) := mul_le_mul_of_nonneg_left h_le hμ.le
    _ < μ * (ε / μ) := mul_lt_mul_of_pos_left hm hμ
    _ = ε := by field_simp

end Real
