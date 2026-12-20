/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import ReasLib.Data.Nat.ZeroDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted series and removal of discounts

Finite real sums with weights `α ^ (2 * k)` inherit uniform upper bounds
as the discount `α` tends to one. For nonnegative terms, such bounds
give summability and an upper bound on the undiscounted sum. This also
applies to each term of a positive linear combination of nonnegative
sequences.

A delay padded with zeros multiplies the weighted sum by the weight at the
lag. For discounts in `[0, 1]`, changing a finite prefix changes the
weighted sum by at most the sum of the absolute prefix errors. These
estimates also control a discounted residual from bounds on auxiliary
supply and residual sequences.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace Real

/-- Every finite undiscounted sum inherits a uniform eventual bound as the discount tends to
one along a nontrivial filter, including when the summands have either sign. -/
theorem sum_range_le_of_discounted_sum_range_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {α : ι → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hα : Tendsto α l (nhds 1))
    (hbound : ∀ N, ∀ᶠ t in l,
      ∑ k ∈ Finset.range N, α t ^ (2 * k) * a k ≤ C) (N : ℕ) :
    ∑ k ∈ Finset.range N, a k ≤ C := by
  have hlimit : Tendsto
      (fun t ↦ ∑ k ∈ Finset.range N, α t ^ (2 * k) * a k)
      l (nhds (∑ k ∈ Finset.range N, a k)) := by
    simpa using tendsto_finsetSum (Finset.range N)
      (fun k _ ↦ (hα.pow (2 * k)).mul_const (a k))
  exact le_of_tendsto hlimit (hbound N)

/-- A uniform eventual bound on the discounted partial sums of a nonnegative real sequence
implies summability of the sequence when the discount tends to one. -/
theorem summable_of_discounted_sum_range_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {α : ι → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα : Tendsto α l (nhds 1))
    (hbound : ∀ N, ∀ᶠ t in l,
      ∑ k ∈ Finset.range N, α t ^ (2 * k) * a k ≤ C) :
    Summable a := by
  exact summable_of_sum_range_le ha
    (sum_range_le_of_discounted_sum_range_le hα hbound)

/-- If the discount tends to one and every discounted partial sum of a nonnegative real
sequence is eventually bounded by the same constant, its undiscounted total has that bound. -/
theorem tsum_le_of_discounted_sum_range_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {α : ι → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα : Tendsto α l (nhds 1))
    (hbound : ∀ N, ∀ᶠ t in l,
      ∑ k ∈ Finset.range N, α t ^ (2 * k) * a k ≤ C) :
    ∑' k, a k ≤ C := by
  exact Real.tsum_le_of_sum_range_le ha
    (sum_range_le_of_discounted_sum_range_le hα hbound)

/-- Even powers preserve nonnegativity of discounted terms. An eventual bound on the
summable discounted series gives the same eventual bound for every partial sum. -/
theorem discounted_sum_range_le_of_tsum_le {ι : Type*}
    {l : Filter ι} {α : ι → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hbound : ∀ᶠ t in l, Summable (fun k ↦ α t ^ (2 * k) * a k) ∧
      ∑' k, α t ^ (2 * k) * a k ≤ C) :
    ∀ N, ∀ᶠ t in l, ∑ k ∈ Finset.range N, α t ^ (2 * k) * a k ≤ C := by
  intro N
  filter_upwards [hbound] with t ht
  have hnonneg : ∀ k, 0 ≤ α t ^ (2 * k) * a k := by
    intro k
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (ha k)
  exact (ht.1.sum_le_tsum (Finset.range N) (fun k _ ↦ hnonneg k)).trans ht.2

/-- A uniform eventual bound on a summable discounted nonnegative real series gives
summability and the same total bound for the undiscounted series as the discount tends to one. -/
theorem summable_tsum_le_of_discounted_tsum_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {α : ι → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα : Tendsto α l (nhds 1))
    (hbound : ∀ᶠ t in l, Summable (fun k ↦ α t ^ (2 * k) * a k) ∧
      ∑' k, α t ^ (2 * k) * a k ≤ C) :
    Summable a ∧ ∑' k, a k ≤ C := by
  have hfinite := discounted_sum_range_le_of_tsum_le ha hbound
  exact ⟨summable_of_discounted_sum_range_le ha hα hfinite,
    tsum_le_of_discounted_sum_range_le ha hα hfinite⟩

end Real

namespace ADMM.UnitCircle

/-- A uniform eventual bound on a summable discounted nonnegative real series as the discount
approaches one from below gives summability and the same bound for the undiscounted series. -/
theorem remove_time_discount {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hbound : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ),
      Summable (fun k ↦ α ^ (2 * k) * a k) ∧
      ∑' k, α ^ (2 * k) * a k ≤ C) :
    Summable a ∧ ∑' k, a k ≤ C := by
  exact Real.summable_tsum_le_of_discounted_tsum_le ha
    (show Tendsto (fun α : ℝ ↦ α) (𝓝[<] (1 : ℝ)) (𝓝 1) from nhdsWithin_le_nhds)
    hbound

/-- A uniform eventual bound on the summable discounted positive linear combination of two
nonnegative sequences implies summability of both sequences as the discount tends to one. -/
theorem two_dissipations_summable_of_discounted_tsum_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {α : ι → ℝ} {R M : ℕ → ℝ} {C ε μ : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hR : ∀ k, 0 ≤ R k) (hM : ∀ k, 0 ≤ M k)
    (hα : Tendsto α l (nhds 1))
    (hbound : ∀ᶠ t in l,
      Summable (fun k ↦ α t ^ (2 * k) * (ε * R k + μ * M k)) ∧
      ∑' k, α t ^ (2 * k) * (ε * R k + μ * M k) ≤ C) :
    Summable R ∧ Summable M := by
  have hnonneg : ∀ k, 0 ≤ ε * R k + μ * M k := fun k ↦
    add_nonneg (mul_nonneg hε.le (hR k)) (mul_nonneg hμ.le (hM k))
  have hs := (Real.summable_tsum_le_of_discounted_tsum_le hnonneg hα hbound).1
  have hsR : Summable (fun k ↦ ε * R k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hε.le (hR k))
      (fun k ↦ le_add_of_nonneg_right (mul_nonneg hμ.le (hM k))) hs
  have hsM : Summable (fun k ↦ μ * M k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hμ.le (hM k))
      (fun k ↦ le_add_of_nonneg_left (mul_nonneg hε.le (hR k))) hs
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] using hsR.mul_left ε⁻¹
  · simpa only [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] using hsM.mul_left μ⁻¹

end ADMM.UnitCircle

namespace Real

/-- For a discount in `[0, 1]`, the error in a discounted partial sum from changing a finite
prefix is bounded by the sum of the absolute prefix errors, uniformly in the truncation horizon. -/
theorem discounted_prefix_error_le {a b : ℕ → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (L : ℕ)
    (htail : ∀ k, L ≤ k → a k = b k) (N : ℕ) :
    |∑ k ∈ Finset.range N, α ^ (2 * k) * (a k - b k)| ≤
      ∑ k ∈ Finset.range L, |a k - b k| := by
  have hterm : ∀ k, |α ^ (2 * k) * (a k - b k)| ≤ |a k - b k| := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hα0 hα1)
  have hsum : ∑ k ∈ Finset.range N, |a k - b k| ≤
      ∑ k ∈ Finset.range L, |a k - b k| := by
    have heq : ∑ k ∈ Finset.range N ∩ Finset.range L, |a k - b k| =
        ∑ k ∈ Finset.range N, |a k - b k| := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hk hnot
      have hkL : L ≤ k := by
        by_contra! h
        exact hnot (Finset.mem_inter.mpr ⟨hk, Finset.mem_range.mpr h⟩)
      rw [htail k hkL, sub_self, abs_zero]
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ ↦ abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hterm k).trans hsum)

/-- For a discount in `[0, 1]`, the absolute discounted total of the difference of two real
sequences that agree from index `L` is bounded by the sum of absolute errors before `L`. -/
theorem discounted_tsum_prefix_error_le {a b : ℕ → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (L : ℕ)
    (htail : ∀ k, L ≤ k → a k = b k) :
    |∑' k, α ^ (2 * k) * (a k - b k)| ≤
      ∑ k ∈ Finset.range L, |a k - b k| := by
  have heq : (∑' k, α ^ (2 * k) * (a k - b k)) =
      ∑ k ∈ Finset.range L, α ^ (2 * k) * (a k - b k) := by
    apply tsum_eq_sum
    intro k hk
    have hkL : L ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [htail k hkL, sub_self, mul_zero]
  rw [heq]
  exact Real.discounted_prefix_error_le hα0 hα1 L htail L

end Real

namespace ADMM.UnitCircle.Supply

/-- Squared time discount, with the first actual graph point indexed by zero. -/
def timeWeight (α : ℝ) (k : ℕ) : ℝ := α ^ (2 * k)

/-- The squared time discount is nonnegative for every real discount. -/
lemma timeWeight_nonneg (α : ℝ) (k : ℕ) : 0 ≤ timeWeight α k := by
  rw [timeWeight, pow_mul]
  exact pow_nonneg (sq_nonneg α) k

/-- Shifting the time index by a lag contributes the squared discount at that lag. -/
lemma timeWeight_add (α : ℝ) (k j : ℕ) :
    timeWeight α (k + j) = timeWeight α j * timeWeight α k := by
  rw [timeWeight, Nat.mul_add, pow_add, mul_comm]
  rfl

/-- Reindexing a zero-extended delay preserves summability and multiplies the
weighted total by the squared lag discount. -/
theorem weighted_zeroDelay {x : ℕ → ℝ} {α : ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * x k)) (j : ℕ) :
    Summable (fun k ↦ timeWeight α k * zeroDelay x j k) ∧
      (∑' k, timeWeight α k * zeroDelay x j k) =
        timeWeight α j * ∑' k, timeWeight α k * x k := by
  let f : ℕ → ℝ := fun k ↦ timeWeight α k * zeroDelay x j k
  have htail : (fun k ↦ f (k + j)) =
      fun k ↦ timeWeight α j * (timeWeight α k * x k) := by
    funext k
    simp only [f, zeroDelay_add, timeWeight_add]
    ring
  have htailSummable : Summable (fun k ↦ f (k + j)) := by
    rw [htail]
    exact hx.mul_left (timeWeight α j)
  have hs : Summable f := (summable_nat_add_iff j).1 htailSummable
  refine ⟨hs, ?_⟩
  have hp : ∑ k ∈ Finset.range j, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : ¬ j ≤ k := Nat.not_le.mpr (Finset.mem_range.mp hk)
    simp only [f, zeroDelay, ite_eq_right hkj, mul_zero]
  have heq := hs.sum_add_tsum_nat_add j
  rw [hp, zero_add, htail, tsum_mul_left] at heq
  exact heq.symm

/-- For a discount in `[0, 1]`, the absolute difference of two summable discounted supply totals
is bounded by the sum of absolute supply errors before their common tail. -/
theorem weighted_totals_prefix_error_le {a b : ℕ → ℝ} {α : ℝ}
    (ha : Summable (fun k ↦ α ^ (2 * k) * a k))
    (hb : Summable (fun k ↦ α ^ (2 * k) * b k))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (L : ℕ)
    (htail : ∀ k, L ≤ k → a k = b k) :
    |(∑' k, α ^ (2 * k) * a k) - (∑' k, α ^ (2 * k) * b k)| ≤
      ∑ k ∈ Finset.range L, |a k - b k| := by
  rw [← ha.tsum_sub hb]
  simpa only [mul_sub] using Real.discounted_tsum_prefix_error_le hα0 hα1 L htail

end ADMM.UnitCircle.Supply

namespace ADMM.UnitCircle.Initialized

/-- For a discount in `[0, 1]`, suppose the four discounted series are summable, the actual
supply total is nonnegative, and the auxiliary supply total plus `ε` times the auxiliary
residual total is nonpositive. With `ε ≥ 0`, the actual residual total scaled by `ε` is
bounded by the sum of absolute supply prefix errors plus `ε` times the absolute error
at residual index zero, when the residuals agree at every positive index. -/
theorem residual_bound_of_prefix_corrections
    {actualSupply auxSupply residual auxResidual : ℕ → ℝ} {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hs : Summable (fun k ↦ α ^ (2 * k) * actualSupply k))
    (hbs : Summable (fun k ↦ α ^ (2 * k) * auxSupply k))
    (hr : Summable (fun k ↦ α ^ (2 * k) * residual k))
    (hbr : Summable (fun k ↦ α ^ (2 * k) * auxResidual k))
    (hε : 0 ≤ ε) (hSupply : 0 ≤ ∑' k, α ^ (2 * k) * actualSupply k)
    (hAux : (∑' k, α ^ (2 * k) * auxSupply k) +
      ε * (∑' k, α ^ (2 * k) * auxResidual k) ≤ 0)
    (L : ℕ) (hSupplyTail : ∀ k, L ≤ k → auxSupply k = actualSupply k)
    (hResidualTail : ∀ k, 1 ≤ k → auxResidual k = residual k) :
    ε * (∑' k, α ^ (2 * k) * residual k) ≤
      (∑ k ∈ Finset.range L, |auxSupply k - actualSupply k|) +
        ε * |auxResidual 0 - residual 0| := by
  have hS := Supply.weighted_totals_prefix_error_le hbs hs hα0 hα1 L hSupplyTail
  have hR := Supply.weighted_totals_prefix_error_le hbr hr hα0 hα1 1 hResidualTail
  simp only [Finset.sum_range_one] at hR
  have hR' := mul_le_mul_of_nonneg_left (abs_le.mp hR).1 hε
  have hS' := (abs_le.mp hS).1
  linarith

end ADMM.UnitCircle.Initialized
