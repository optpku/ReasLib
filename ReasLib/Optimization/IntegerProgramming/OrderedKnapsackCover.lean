/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Knapsack
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered minimal covers for knapsack lifting

A knapsack cover is presented as an initial segment of the items, with
nonincreasing weights on that segment. The module defines its partial weight
sums and its excess over capacity. It expresses suffix weights as differences
of partial sums and shows that minimality of the cover bounds the excess by
each individual cover weight.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.2.1.
-/

@[expose] public section

open scoped BigOperators

namespace OrderedKnapsackCover

variable {n : ℕ}

/-- The prefix cover consists of the indices in `Fin n` with natural value less than `t`. -/
def «prefix»
    (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i < t

/-- Membership in `OrderedKnapsackCover.prefix t` means that the index lies among the first `t`
positions. -/
@[simp] theorem mem_prefix_iff
    {t : ℕ}
    {j : Fin n} :
    j ∈ OrderedKnapsackCover.prefix t ↔ j < t := by
  simp [OrderedKnapsackCover.prefix]

/-- The ordered cover weights `a₁, ..., a_t` are the restriction of `weights` along `Fin.castLE
ht`. -/
def prefixWeights
    (weights : Fin n → ℕ)
    {t : ℕ}
    (ht : t ≤ n) : Fin t → ℕ :=
  fun i ↦ weights (i.castLE ht)

/-- `HasDescendingWeights weights ht` means that the cover weights satisfy `a₁ ≥ a₂ ≥ ··· ≥
a_t`. -/
def HasDescendingWeights
    (weights : Fin n → ℕ)
    {t : ℕ}
    (ht : t ≤ n) : Prop :=
  Antitone (prefixWeights weights ht)

/-- The partial sum `μ_h = ∑_{ℓ=1}^h a_ℓ` extends to all natural indices by summing the first
`h` weights with zero contributions beyond the cover length `t`. -/
def prefixSum
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n) : ℕ → ℕ :=
  fun h ↦
    (Finset.range h).sum fun ℓ ↦
      if hℓ : ℓ < t then weights ⟨ℓ, Nat.lt_of_lt_of_le hℓ ht⟩ else 0

/-- The prefix cover `{i | i < t}` is exactly the image of `Fin t` in `Fin n` under `Fin.castLE
ht`. -/
theorem prefix_eq_map_castLE
    (t : ℕ)
    (ht : t ≤ n) :
    OrderedKnapsackCover.prefix (n := n) t =
      (Finset.univ : Finset (Fin t)).map
        ⟨fun i ↦ i.castLE ht, by
          intro a b hab
          exact Fin.ext (congrArg (fun x : Fin n ↦ x.1) hab)
        ⟩ := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_map]
    refine ⟨⟨j, mem_prefix_iff.mp hj⟩, by simp, ?_⟩
    simp
  · intro hj
    rw [Finset.mem_map] at hj
    rcases hj with ⟨i, -, hij⟩
    subst hij
    simp [OrderedKnapsackCover.prefix]

/-- Summing the weights over the prefix cover gives the partial sum `μ_t`. -/
theorem sum_prefix_eq_prefixSum
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n) :
    (OrderedKnapsackCover.prefix t).sum weights = prefixSum weights t ht t := by
  let g : ℕ → ℕ := fun ℓ ↦
    if hℓ : ℓ < t then weights ⟨ℓ, Nat.lt_of_lt_of_le hℓ ht⟩ else 0
  -- Reindex the prefix cover by the canonical embedding `Fin t ↪ Fin n`.
  rw [prefix_eq_map_castLE (n := n) t ht]
  rw [Finset.sum_map]
  calc
    ∑ x : Fin t, weights (x.castLE ht)
      = ∑ x : Fin t, g x := by
          apply Finset.sum_congr rfl
          intro x hx
          dsimp [g]
          have hxcast : x.castLE ht = ⟨↑x, Nat.lt_of_lt_of_le x.isLt ht⟩ := by
            exact Fin.ext rfl
          rw [hxcast]
          simp [x.isLt]
    _ = ∑ ℓ ∈ Finset.range t, g ℓ := by
          simpa using (Fin.sum_univ_eq_sum_range g t)
    _ = prefixSum weights t ht t := by
          simp [g, prefixSum]

/-- The partial sum at `s` agrees for cover cutoffs `s` and `t` when `s ≤ t`. -/
theorem prefixSum_cutoff_eq
    (weights : Fin n → ℕ)
    {s t : ℕ}
    (hsn : s ≤ n)
    (htn : t ≤ n)
    (hst : s ≤ t) :
    prefixSum weights s hsn s = prefixSum weights t htn s := by
  -- Every summand in `range s` lies below both cutoffs `s` and `t`.
  unfold prefixSum
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hℓs : ℓ < s := Finset.mem_range.mp hℓ
  have hℓt : ℓ < t := Nat.lt_of_lt_of_le hℓs hst
  simp [hℓs, hℓt]

/-- Once the partial-sum index has reached the cover length `t`, adding one more index does not
change `μ`. -/
theorem prefixSum_succ_of_ge
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (s : ℕ)
    (hs : t ≤ s) :
    prefixSum weights t ht (s + 1) = prefixSum weights t ht s := by
  -- Past the first `t` cover positions, the extra summand is the forced zero branch.
  rw [prefixSum, prefixSum, Finset.sum_range_succ]
  simp [Nat.not_lt.mpr hs]

/-- The partial sums stabilize at `μ_t` for every index `s ≥ t`. -/
theorem prefixSum_eq_of_ge
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (s : ℕ)
    (hs : t ≤ s) :
    prefixSum weights t ht s = prefixSum weights t ht t := by
  -- Step from `t` to `s` using the fact that every later increment is zero.
  rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
  induction k with
  | zero =>
      simp
  | succ k hk =>
      have hstep :
          prefixSum weights t ht ((t + k) + 1) =
            prefixSum weights t ht (t + k) := by
        rw [prefixSum_succ_of_ge weights t ht (t + k) (Nat.le_add_right t k)]
      simpa [Nat.add_assoc] using hstep.trans (hk (Nat.le_add_right t k))

/-- The cover excess `λ = μ_t - b` is the total prefix weight minus the capacity in natural
arithmetic. -/
def excess
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n) : ℕ :=
  prefixSum weights t ht t - capacity

/-- An ordered cover setup consists of a prefix minimal cover `C` with descending cover
weights, item weights in `(0, capacity]`, the associated partial-sum sequence `μ`, and the
cover excess `lam`. -/
def IsSetup
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (lam : ℕ) : Prop :=
  ∃ t, ∃ ht : t ≤ n,
    C = OrderedKnapsackCover.prefix t ∧
      HasDescendingWeights weights ht ∧
      (∀ j, 0 < weights j) ∧
      (∀ j, weights j ≤ capacity) ∧
      IsMinimalKnapsackCover weights capacity C ∧
      μ = prefixSum weights t ht ∧
      lam = excess weights capacity t ht

/-- A shorter prefix cover is contained in a longer one. -/
theorem prefix_mono
    {s t : ℕ}
    (hst : s ≤ t) :
    OrderedKnapsackCover.prefix (n := n) s ⊆ OrderedKnapsackCover.prefix t := by
  -- Membership is just the corresponding strict inequality on indices.
  intro i hi
  exact mem_prefix_iff.mpr
    (Nat.lt_of_lt_of_le (mem_prefix_iff.mp hi) hst)

/-- The prefix cover `{i | i < t}` has exactly `t` elements when `t ≤ n`. -/
theorem card_prefix
    (t : ℕ)
    (ht : t ≤ n) :
    (OrderedKnapsackCover.prefix (n := n) t).card = t := by
  -- Reindex the prefix cover by `Fin t`.
  rw [prefix_eq_map_castLE (n := n) t ht]
  simp

/-- Filtering the prefix cover by `s ≤ i` removes the shorter prefix
`OrderedKnapsackCover.prefix s`. -/
theorem prefix_filter_ge_eq_sdiff
    (t s : ℕ) :
    (OrderedKnapsackCover.prefix (n := n) t).filter (fun i : Fin n ↦ s ≤ (i : ℕ)) =
      OrderedKnapsackCover.prefix t \ OrderedKnapsackCover.prefix s := by
  -- On the prefix cover, `s ≤ i` is equivalent to `i ∉ OrderedKnapsackCover.prefix s`.
  ext i
  simp [mem_prefix_iff]

/-- The weights on the suffix `{i ∈ C | s ≤ i}` sum to `μ_t - μ_s`. -/
theorem sum_prefix_suffix
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (s : ℕ)
    (hst : s ≤ t) :
    ((OrderedKnapsackCover.prefix (n := n) t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))).sum weights =
      prefixSum weights t ht t - prefixSum weights t ht s := by
  -- Rewrite the suffix as a set difference and compare the two prefix sums.
  rw [prefix_filter_ge_eq_sdiff]
  have hsubset : OrderedKnapsackCover.prefix (n := n) s ⊆ OrderedKnapsackCover.prefix t :=
    prefix_mono (n := n) hst
  have hsdiff :
      (OrderedKnapsackCover.prefix t \ OrderedKnapsackCover.prefix s).sum weights +
          (OrderedKnapsackCover.prefix s).sum weights =
        (OrderedKnapsackCover.prefix t).sum weights := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (Finset.sum_sdiff hsubset (f := weights))
  have hs_sum :
      (OrderedKnapsackCover.prefix s).sum weights = prefixSum weights t ht s := by
    calc
      (OrderedKnapsackCover.prefix s).sum weights = prefixSum weights s (Nat.le_trans hst ht) s := by
        rw [sum_prefix_eq_prefixSum]
      _ = prefixSum weights t ht s := by
        rw [prefixSum_cutoff_eq weights (Nat.le_trans hst ht) ht hst]
  have hsdiff' :
      (OrderedKnapsackCover.prefix t \ OrderedKnapsackCover.prefix s).sum weights +
          prefixSum weights t ht s =
        prefixSum weights t ht t := by
    calc
      (OrderedKnapsackCover.prefix t \ OrderedKnapsackCover.prefix s).sum weights + prefixSum weights t ht s
          = (OrderedKnapsackCover.prefix t \ OrderedKnapsackCover.prefix s).sum weights +
              (OrderedKnapsackCover.prefix s).sum weights := by rw [← hs_sum]
      _ = (OrderedKnapsackCover.prefix t).sum weights := hsdiff
      _ = prefixSum weights t ht t := by rw [sum_prefix_eq_prefixSum]
  exact Nat.eq_sub_of_add_eq hsdiff'

/-- The suffix `{i ∈ C | s ≤ i}` has exactly `t - s` elements. -/
theorem card_prefix_suffix
    (t s : ℕ)
    (ht : t ≤ n)
    (hst : s ≤ t) :
    ((OrderedKnapsackCover.prefix (n := n) t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))).card = t - s := by
  -- Rewrite the suffix as a difference of the two prefix covers and compare cardinalities.
  rw [prefix_filter_ge_eq_sdiff]
  rw [Finset.card_sdiff_of_subset (prefix_mono (n := n) hst)]
  rw [card_prefix (n := n) t ht, card_prefix (n := n) s (Nat.le_trans hst ht)]

/-- Evaluating `prefixWeights weights ht` at `i` recovers the corresponding cover
weight from the first `t` indices. -/
@[simp] theorem prefixWeights_apply
    (weights : Fin n → ℕ)
    {t : ℕ}
    (ht : t ≤ n)
    (i : Fin t) :
    prefixWeights weights ht i = weights (i.castLE ht) :=
  rfl

/-- Expanding `HasDescendingWeights weights ht` recovers that the ordered cover
weights are antitone. -/
theorem hasDescendingWeights_iff
    (weights : Fin n → ℕ)
    {t : ℕ}
    (ht : t ≤ n) :
    HasDescendingWeights weights ht ↔
      Antitone (prefixWeights weights ht) :=
  Iff.rfl

/-- The initial partial sum is `μ₀ = 0`. -/
theorem prefixSum_zero
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n) :
    prefixSum weights t ht 0 = 0 := by
  -- The initial partial sum is the empty sum over `range 0`.
  simp [prefixSum]

/-- For `h < t`, the next partial sum satisfies `μ_{h+1} = μ_h + a_{h+1}` in
zero-based `Fin` indexing. -/
theorem prefixSum_succ_of_lt
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (h : ℕ)
    (hh : h < t) :
    prefixSum weights t ht (h + 1) =
      prefixSum weights t ht h + prefixWeights weights ht ⟨h, hh⟩ := by
  -- Split the next partial sum at the new index `h`.
  rw [prefixSum, prefixSum, Finset.sum_range_succ]
  -- The new summand is exactly the `h`th cover weight because `h < t`.
  simp [prefixWeights, hh]

/-- Expanding `excess weights capacity t ht` recovers the formula
`λ = μ_t - b`. -/
theorem excess_eq
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n) :
    excess weights capacity t ht =
      prefixSum weights t ht t - capacity :=
  rfl

/-- Minimality of the prefix cover implies `λ ≤ a_r` for every cover
index `r < t`. -/
theorem excess_le_prefixWeight
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hC : IsMinimalKnapsackCover weights capacity («prefix» t))
    (r : Fin t) :
    excess weights capacity t ht ≤ prefixWeights weights ht r := by
  have hr : r.castLE ht ∈ OrderedKnapsackCover.prefix t := mem_prefix_iff.mpr r.isLt
  simpa only [excess_eq, prefixWeights_apply, sum_prefix_eq_prefixSum weights t ht] using
    IsMinimalKnapsackCover.excess_le_weight weights capacity (OrderedKnapsackCover.prefix t)
      hC (r.castLE ht) hr

end OrderedKnapsackCover
