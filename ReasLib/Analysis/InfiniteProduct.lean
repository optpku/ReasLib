/-
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2025 Yantao Li, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang,
  ReasLib, fixed-point-iterations-in-lean, Yantao Li, Yifan Bai
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Infinite products of complementary factors

For a real sequence with `0 ≤ bₙ < 1`, the partial products of
`1 - bₙ` tend to zero exactly when the series of the `bₙ` diverges.
An exponential bound in terms of the negated partial sums gives the
vanishing limit in the divergent case. For a summable sequence, the
partial products converge to a nonzero infinite product. For finite sets of
indices, the product equals the exponential of the sum of the logarithms.
In the divergent case, products over intervals with any fixed starting index
also tend to zero.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 13.
-/

@[expose] public section

open Filter
open scoped Topology

/-- Finite products of real complementary factors are bounded above by the exponential of
the negated partial sums when each term is less than one. -/
lemma prod_one_sub_le_exp_neg_sum_range
    {b : ℕ → ℝ} (hb_lt_one : ∀ n, b n < 1) (m : ℕ) :
    ∏ n ∈ Finset.range m, (1 - b n) ≤ Real.exp (-∑ n ∈ Finset.range m, b n) := by
  -- Compare each factor with `exp (-b n)` and then collapse the exponential product.
  calc
    ∏ n ∈ Finset.range m, (1 - b n)
        ≤ ∏ n ∈ Finset.range m, Real.exp (-b n) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro n hn
            exact sub_nonneg.mpr (le_of_lt (hb_lt_one n))
          · intro n hn
            simpa only using Real.one_sub_le_exp_neg (b n)
    _ = Real.exp (∑ n ∈ Finset.range m, -b n) := by
      symm
      exact Real.exp_sum (Finset.range m) fun n ↦ -b n
    _ = Real.exp (-∑ n ∈ Finset.range m, b n) := by
      congr 1
      simp

/-- The infinite product of complementary factors of a summable real sequence with terms
in `[0, 1)` is nonzero. -/
lemma tprod_one_sub_ne_zero_of_summable
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ∏' n, (1 - b n) ≠ 0 := by
  have h_norm_summable : Summable (fun n ↦ ‖-b n‖) := by
    -- The norm summability input matches `b` because the terms are already nonnegative.
    simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg, hb_nonneg] using h_summable
  have h_nonzero : ∀ n, 1 + -b n ≠ 0 := by
    -- Each factor stays strictly positive because `b n < 1`.
    intro n
    linarith [hb_lt_one n]
  -- Rewrite `1 - b n` as `1 + (-b n)` to invoke the standard infinite-product lemma.
  simpa only [sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun n ↦ -b n) h_nonzero h_norm_summable)

/-- Partial products of complementary factors of a summable real sequence with terms in
`[0, 1)` do not converge to zero. -/
lemma summable_prod_one_sub_not_tendsto_zero_range
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ¬ Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  intro h_tendsto_zero
  have h_multipliable : Multipliable (fun n ↦ 1 - b n) := by
    -- Summability of `b` gives multipliability of `1 + (-b n)`.
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable h_summable.neg
  have h_tendsto_tprod :
      Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop
        (𝓝 (∏' n, (1 - b n))) := by
    -- The canonical partial products converge to the infinite product.
    simpa only [sub_eq_add_neg] using h_multipliable.tendsto_prod_tprod_nat
  have h_tprod_ne_zero :
      ∏' n, (1 - b n) ≠ 0 :=
    tprod_one_sub_ne_zero_of_summable hb_nonneg hb_lt_one h_summable
  have h_tprod_eq_zero : ∏' n, (1 - b n) = 0 :=
    tendsto_nhds_unique h_tendsto_tprod h_tendsto_zero
  exact h_tprod_ne_zero h_tprod_eq_zero

/-- For a real sequence with terms in `[0, 1)`, complementary products over `range m`
tend to zero exactly when the sequence is not summable. -/
theorem prod_one_sub_tendsto_zero_iff_not_summable_range
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  constructor
  · intro h_tendsto h_summable
    -- In the summable case, the canonical infinite product converges to a nonzero limit.
    exact summable_prod_one_sub_not_tendsto_zero_range hb_nonneg hb_lt_one h_summable h_tendsto
  · intro h_not_summable
    have h_exp_tendsto :
        Tendsto (fun m : ℕ ↦ Real.exp (-∑ n ∈ Finset.range m, b n)) atTop (𝓝 0) := by
      -- Nonsummability of a nonnegative series forces its partial sums to diverge to `+∞`.
      have h_sum_tendsto :
          Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, b n) atTop atTop :=
        (not_summable_iff_tendsto_nat_atTop_of_nonneg hb_nonneg).mp h_not_summable
      -- Exponentiating the negated partial sums gives a comparison sequence tending to `0`.
      simpa only [Function.comp_def] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_sum_tendsto))
    -- Squeeze the partial products between `0` and the exponential majorant.
    refine squeeze_zero ?_ ?_ h_exp_tendsto
    · intro m
      exact Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (le_of_lt (hb_lt_one n))
    · intro m
      exact prod_one_sub_le_exp_neg_sum_range hb_lt_one m

/-- For a real sequence with terms in `[0, 1)`, complementary products through index `m`
tend to zero exactly when the sequence is not summable. -/
theorem prod_one_sub_tendsto_zero_iff_not_summable
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  rw [Filter.tendsto_add_atTop_iff_nat
    (f := fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) 1]
  exact prod_one_sub_tendsto_zero_iff_not_summable_range hb_nonneg hb_lt_one

namespace Real

/-- A finite product of factors `1 - α i > 0` equals the exponential of the sum of
their logarithms and is bounded by the exponential of the sum of `-α i`. -/
theorem prod_one_sub_eq_exp_sum_log_le {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (hα : ∀ i ∈ s, α i < 1) :
    (∏ i ∈ s, (1 - α i)) = exp (∑ i ∈ s, log (1 - α i)) ∧
      exp (∑ i ∈ s, log (1 - α i)) ≤ exp (∑ i ∈ s, -α i) := by
  constructor
  · rw [exp_sum]
    exact Finset.prod_congr rfl fun i hi => (exp_log (sub_pos.mpr (hα i hi))).symm
  · apply exp_le_exp.mpr
    refine Finset.sum_le_sum fun i hi => ?_
    simpa only [sub_sub_cancel_left] using log_le_sub_one_of_pos (sub_pos.mpr (hα i hi))

/-- If the partial sums of weights in `(0, 1)` diverge to infinity, the product of
`1 - α k` over `[m, n]` tends to zero for each fixed starting index `m`. -/
theorem tendsto_prod_Icc_one_sub (α : ℕ → ℝ) (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) (m : ℕ) :
    Tendsto (fun n => ∏ k ∈ Finset.Icc m n, (1 - α k)) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k => α (k + m)
  have hα_not_summable : ¬ Summable α :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hα k).1.le)).mpr hsum
  have hb_not_summable : ¬ Summable b :=
    fun hb => hα_not_summable ((summable_nat_add_iff m).mp hb)
  have hprod := (prod_one_sub_tendsto_zero_iff_not_summable_range
    (b := b) (fun k => (hα (k + m)).1.le) (fun k => (hα (k + m)).2)).mpr hb_not_summable
  have hindex : Tendsto (fun n : ℕ => (n + 1) - m) atTop atTop :=
    (tendsto_sub_atTop_nat m).comp (tendsto_add_atTop_nat 1)
  have hinterval (n : ℕ) :
      (∏ k ∈ Finset.Icc m n, (1 - α k)) = ∏ k ∈ Finset.range ((n + 1) - m), (1 - b k) := by
    have hIcc : Finset.Icc m n = Finset.Ico m (n + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ => by simp only [b, Nat.add_comm m k]
  simpa only [Function.comp_def, hinterval] using hprod.comp hindex

end Real
