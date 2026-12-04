/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered flow-cover capacities

An enumeration of a flow cover gives a sequence of capacities and its prefix
sums. These sums express the residual capacity after removing a prefix and
the accumulated penalty when a fixed amount is subtracted from each prefix
entry. Under a nonincreasing order, the first `k` positions bound the
total capacity of any `k`-element subset. The cut index is the last position
whose capacity is strictly above the penalty threshold, whenever such a
position exists.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

@[expose] public section

variable {n : ℕ}

namespace OrderedFlowCover

/-- `enumerates C coverOrder` means that the range of the embedding
`coverOrder : Fin C.card ↪ Fin n` is exactly the finite cover `C`. -/
def enumerates
    (C : Finset (Fin n)) (coverOrder : Fin C.card ↪ Fin n) : Prop :=
  Set.range coverOrder = (↑C : Set (Fin n))

/-- The one-based coefficient sequence along `coverOrder`, with value zero at index zero
and at every index greater than `C.card`. -/
def weight
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) : ℕ → ℝ
  | 0 => 0
  | h + 1 =>
      if hh : h < C.card then a (coverOrder ⟨h, hh⟩) else 0

/-- At an in-range position `h + 1`, the weight equals `a` evaluated at the `h`-th
entry of `coverOrder`. -/
theorem weight_succ
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n)
    {h : ℕ} (hh : h < C.card) :
    weight C a coverOrder (h + 1) = a (coverOrder ⟨h, hh⟩) := by
  simp [weight, hh]

/-- The partial sums `μ_h = a_{j_1} + ⋯ + a_{j_h}` of the one-based, zero-padded
coefficient sequence along `coverOrder`, recursively accumulated from zero. -/
def partialSum
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) : ℕ → ℝ
  | 0 => 0
  | h + 1 =>
      partialSum C a coverOrder h +
        weight C a coverOrder (h + 1)

/-- Consecutive partial sums differ by the next coefficient:
`μ_{h+1} = μ_h + a_{j_{h+1}}`, including the zero-padded positions. -/
theorem partialSum_succ
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) (h : ℕ) :
    partialSum C a coverOrder (h + 1) =
      partialSum C a coverOrder h +
        weight C a coverOrder (h + 1) := by
  rfl

/-- `isCutIndex a C coverOrder lam r` means that `r` lies between one and `C.card`,
its weight strictly exceeds `lam`, and all later weights through `C.card` are at most `lam`. -/
def isCutIndex
    (a : Fin n → ℝ) (C : Finset (Fin n)) (coverOrder : Fin C.card ↪ Fin n)
    (lam : ℝ) (r : ℕ) : Prop :=
  1 ≤ r ∧
    r ≤ C.card ∧
      lam < weight C a coverOrder r ∧
        ∀ h, r < h → h ≤ C.card → weight C a coverOrder h ≤ lam

end OrderedFlowCover


open scoped BigOperators
open OrderedFlowCover

variable (a : Fin n → ℝ) (C : Finset (Fin n))
variable (coverOrder : Fin C.card ↪ Fin n)

/-- Every entry of an enumerating order belongs to the cover it
enumerates. -/
theorem OrderedFlowCover.enumerates_mem
    (hcoverOrder : enumerates C coverOrder)
    (h : Fin C.card) :
    coverOrder h ∈ C := by
  -- Rewrite the set-range enumeration statement at the concrete ordered cover entry.
  have hmem : coverOrder h ∈ Set.range coverOrder := ⟨h, rfl⟩
  rw [enumerates] at hcoverOrder
  rw [hcoverOrder] at hmem
  exact hmem

/-- `μ_h` is the sum of the first `h` ordered cover weights. -/
theorem OrderedFlowCover.partialSum_eq_sum_range_weights
    (h : ℕ) :
    partialSum C a coverOrder h =
      Finset.sum (Finset.range h) (fun i ↦ weight C a coverOrder (i + 1)) := by
  induction h with
  | zero =>
      -- The empty prefix has zero partial sum and zero range sum.
      simp [partialSum]
  | succ h ih =>
      -- Unfold the next ordered coefficient and append the last range term.
      rw [partialSum_succ, ih, Finset.sum_range_succ]

/-- When `coverOrder` enumerates the flow cover `C`, the final ordered partial sum satisfies the
canonical cover-sum identity `μ_|C| = ∑ j ∈ C, a j`. -/
theorem partialSum_card_eq_cover_sum
    (hcoverOrder : enumerates C coverOrder) :
    partialSum C a coverOrder C.card = ∑ j ∈ C, a j := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < C.card then a (coverOrder ⟨i, hi⟩) else 0
  have hmap : Finset.univ.map coverOrder = C := by
    -- Turn the set-range enumeration hypothesis into the corresponding finite-map identity.
    rw [enumerates] at hcoverOrder
    ext j
    constructor
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨i, -, rfl⟩
      exact OrderedFlowCover.enumerates_mem (C := C) (coverOrder := coverOrder) hcoverOrder i
    · intro hj
      have hmem : j ∈ Set.range coverOrder := by
        rw [hcoverOrder]
        exact hj
      rcases hmem with ⟨i, rfl⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  calc
    partialSum C a coverOrder C.card = ∑ i ∈ Finset.range C.card, g i := by
      -- Rewrite the ordered partial sum as the range sum of the ordered coefficients.
      rw [OrderedFlowCover.partialSum_eq_sum_range_weights (C := C) (a := a) (coverOrder := coverOrder) C.card]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < C.card := Finset.mem_range.mp hi
      dsimp [g]
      simp [weight_succ, hi_lt]
    _ = ∑ i : Fin C.card, g i := by
      -- Convert the natural-indexed range sum back to the canonical `Fin` sum.
      symm
      simpa using (Fin.sum_univ_eq_sum_range g C.card)
    _ = ∑ i : Fin C.card, a (coverOrder i) := by
      -- Each `g i` is exactly the ordered coefficient because `i` already lies in the cover range.
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [g]
      have hi_eq : (⟨↑i, i.isLt⟩ : Fin C.card) = i := Fin.ext rfl
      simp [i.isLt, hi_eq]
    _ = ∑ j ∈ Finset.univ.map coverOrder, a j := by
      -- Reindex the full ordered sum by the finite image of `coverOrder`.
      symm
      rw [Finset.sum_map]
    _ = ∑ j ∈ C, a j := by
      simpa [hmap]

/-- The penalty contribution of the first `k` ordered cover positions is
`μ_k - k λ`. -/
theorem prefixPenaltySum_eq
    (lam : ℝ) {k : ℕ} (hk : k ≤ C.card) :
    (∑ i : Fin C.card, if i.1 < k then a (coverOrder i) - lam else 0) =
      partialSum C a coverOrder k - (k : ℝ) * lam := by
  let guarded : ℕ → ℝ := fun i ↦
    if hi : i < C.card then
      if i < k then a (coverOrder ⟨i, hi⟩) - lam else 0
    else 0
  let orderedCoeff : ℕ → ℝ := fun i ↦
    if hi : i < C.card then a (coverOrder ⟨i, hi⟩) else 0
  have hprefix :
      ∑ i ∈ Finset.range k, orderedCoeff i = partialSum C a coverOrder k := by
    -- The first `k` ordered coefficients sum to `μ_k`.
    rw [OrderedFlowCover.partialSum_eq_sum_range_weights (C := C) (a := a) (coverOrder := coverOrder) k]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hi_card : i < C.card := lt_of_lt_of_le hi_lt hk
    dsimp [orderedCoeff]
    simp [weight_succ, hi_lt, hi_card]
  calc
    (∑ i : Fin C.card, if i.1 < k then a (coverOrder i) - lam else 0) =
        ∑ i ∈ Finset.range C.card, guarded i := by
      -- Expand the `Fin` sum into a guarded range sum over natural indices.
      trans ∑ i : Fin C.card, guarded i
      · apply Finset.sum_congr rfl
        intro i hi
        dsimp [guarded]
        have hi_eq : (⟨↑i, i.isLt⟩ : Fin C.card) = i := Fin.ext rfl
        simp [i.isLt, hi_eq]
      · simpa using (Fin.sum_univ_eq_sum_range guarded C.card)
    _ = ∑ i ∈ Finset.range k, guarded i := by
      -- Outside the prefix `range k` every guarded summand is zero.
      rw [← Finset.sum_subset
        (s₁ := Finset.range k)
        (s₂ := Finset.range C.card)
        (by
          intro i hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hk))]
      intro i _ hi_not_mem
      dsimp [guarded]
      have hnotlt : ¬ i < k := by
        intro hik
        exact hi_not_mem (Finset.mem_range.mpr hik)
      by_cases hi_card : i < C.card
      · simp [hi_card, hnotlt]
      · simp [hi_card]
    _ = ∑ i ∈ Finset.range k, (orderedCoeff i - lam) := by
      -- Inside `range k` the outer guard and the prefix guard are both active.
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hi_card : i < C.card := lt_of_lt_of_le hi_lt hk
      dsimp [guarded, orderedCoeff]
      simp [hi_lt, hi_card]
    _ = ∑ i ∈ Finset.range k, orderedCoeff i - ∑ i ∈ Finset.range k, lam := by
      -- Separate the coefficient sum from the constant penalty contribution.
      rw [Finset.sum_sub_distrib]
    _ = partialSum C a coverOrder k - (k : ℝ) * lam := by
      -- The first part is `μ_k`, and the second is exactly `k` copies of `λ`.
      rw [hprefix]
      simp

/-- Zeroing the first `k` ordered positions leaves exactly the tail
capacity `μ_|C| - μ_k`. -/
theorem OrderedFlowCover.suffixCapacity_eq_partialSum_sub
    {k : ℕ} (hk : k ≤ C.card) :
    (∑ i : Fin C.card, if k ≤ i.1 then a (coverOrder i) else 0) =
      partialSum C a coverOrder C.card - partialSum C a coverOrder k := by
  have hfull :
      (∑ i : Fin C.card, a (coverOrder i)) = partialSum C a coverOrder C.card := by
    -- Specializing the prefix identity to `λ = 0` and `k = |C|` recovers the full ordered sum.
    simpa using
      (prefixPenaltySum_eq
        (a := a) (C := C) (coverOrder := coverOrder) (lam := (0 : ℝ))
        (k := C.card) (hk := le_rfl))
  have hprefix :
      (∑ i : Fin C.card, if i.1 < k then a (coverOrder i) else 0) =
        partialSum C a coverOrder k := by
    -- The same `λ = 0` specialization gives the prefix capacity sum `μ_k`.
    simpa using
      (prefixPenaltySum_eq
        (a := a) (C := C) (coverOrder := coverOrder) (lam := (0 : ℝ))
        (k := k) (hk := hk))
  calc
    (∑ i : Fin C.card, if k ≤ i.1 then a (coverOrder i) else 0) =
        ∑ i : Fin C.card, (a (coverOrder i) - if i.1 < k then a (coverOrder i) else 0) := by
      -- Each ordered coefficient splits into its prefix part and its tail part.
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hik : i.1 < k
      · simp [hik, Nat.not_le_of_lt hik]
      · have hk_le_i : k ≤ i.1 := Nat.le_of_not_gt hik
        simp [hik, hk_le_i]
    _ = (∑ i : Fin C.card, a (coverOrder i)) -
          (∑ i : Fin C.card, if i.1 < k then a (coverOrder i) else 0) := by
      -- Sum the pointwise decomposition over the full ordered cover.
      rw [Finset.sum_sub_distrib]
    _ = partialSum C a coverOrder C.card - partialSum C a coverOrder k := by
      -- Replace the full and prefix ordered sums by their `μ`-formulas.
      rw [hfull, hprefix]

/-- A finite set of ordered cover positions with values all below `m`
contains at most `m` elements. -/
theorem OrderedFlowCover.card_le_of_val_lt
    {m : ℕ} (K : Finset (Fin C.card))
    (hK : ∀ i ∈ K, i.1 < m) :
    K.card ≤ m := by
  classical
  let f : ↥K → Fin m := fun i ↦ ⟨i.1.1, hK i.1 i.2⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun x : Fin m ↦ x.1) hij
  -- Inject the subtype of `K` into `Fin m` and compare cardinalities.
  simpa [f, Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Among the ordered cover coefficients, the sum over any finite subset is
at most the sum of the first `|K|` ordered coefficients. -/
theorem OrderedFlowCover.orderedSubsetSum_le_partialSum_card
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (K : Finset (Fin C.card)) :
    Finset.sum K (fun i ↦ a (coverOrder i)) ≤ partialSum C a coverOrder K.card := by
  classical
  refine Finset.strongInductionOn K ?_
  intro K ih
  by_cases hK : K.Nonempty
  · let m : Fin C.card := K.max' hK
    let K' : Finset (Fin C.card) := K.erase m
    have hm_mem : m ∈ K := by
      -- Record the maximal selected index so the induction can peel it off.
      exact Finset.max'_mem K hK
    have hK'_ssub : K' ⊂ K := by
      simpa [K'] using Finset.erase_ssubset hm_mem
    have hsum_split :
        Finset.sum K (fun i ↦ a (coverOrder i)) =
          Finset.sum K' (fun i ↦ a (coverOrder i)) + a (coverOrder m) := by
      -- Split the subset sum into the erased remainder plus the maximal term.
      simp [K', hm_mem, Finset.sum_erase_add]
    have hK'_bound :
        Finset.sum K' (fun i ↦ a (coverOrder i)) ≤ partialSum C a coverOrder K'.card := by
      exact ih K' hK'_ssub
    have hcard_le_card : K.card ≤ C.card := by
      simpa using Finset.card_le_univ K
    have hKcard_pos : 0 < K.card := Finset.card_pos.mpr hK
    have hK'_card : K'.card = K.card - 1 := by
      simp [K', hm_mem]
    have hK'_card_succ : K'.card + 1 = K.card := by
      rw [hK'_card]
      omega
    have hK'_lt_card : K'.card < C.card := by
      have hsucc_le : K'.card + 1 ≤ C.card := by
        simpa [hK'_card_succ] using hcard_le_card
      exact lt_of_lt_of_le (Nat.lt_succ_self K'.card) hsucc_le
    have hall_lt_succ : ∀ i ∈ K, i.1 < m.1 + 1 := by
      intro i hi
      exact Nat.lt_succ_of_le <| show i.1 ≤ m.1 from by
        exact Fin.val_le_of_le (Finset.le_max' K i hi)
    have hcard_le_succ : K.card ≤ m.1 + 1 := by
      -- A subset of values below `m + 1` has at most `m + 1` elements.
      exact OrderedFlowCover.card_le_of_val_lt (C := C) (K := K) hall_lt_succ
    have hK'_le_m : K'.card ≤ m.1 := by
      have hsucc_le : K'.card + 1 ≤ m.1 + 1 := by
        simpa [hK'_card_succ] using hcard_le_succ
      exact Nat.succ_le_succ_iff.mp hsucc_le
    let i0 : Fin C.card := ⟨K'.card, hK'_lt_card⟩
    have hmono :
        a (coverOrder m) ≤ a (coverOrder i0) := by
      -- The maximal selected index lies at or after the last index of the initial segment.
      exact hordered (show i0 ≤ m from hK'_le_m)
    have hstep :
        partialSum C a coverOrder K.card =
          partialSum C a coverOrder K'.card + a (coverOrder i0) := by
      -- The next partial sum adds exactly the ordered coefficient at position `K'.card + 1`.
      rw [← hK'_card_succ, partialSum_succ, weight_succ C a coverOrder hK'_lt_card]
    calc
      Finset.sum K (fun i ↦ a (coverOrder i))
          = Finset.sum K' (fun i ↦ a (coverOrder i)) + a (coverOrder m) := hsum_split
      _ ≤ partialSum C a coverOrder K'.card + a (coverOrder i0) := by
            linarith
      _ = partialSum C a coverOrder K.card := by
            rw [hstep]
  · have hK_empty : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
    -- The empty subset contributes zero on both sides.
    simp [hK_empty, partialSum]

/-- The capacity part of the ordered prefix sums is monotone when the
ordered coefficients are nonnegative. -/
theorem partialSum_mono_of_nonneg
    (ha_nonneg : ∀ j, 0 ≤ a j)
    {k h : ℕ} (hkh : k ≤ h) (hh_card : h ≤ C.card) :
    partialSum C a coverOrder k ≤ partialSum C a coverOrder h := by
  have hk_card : k ≤ C.card := le_trans hkh hh_card
  have hk_sum :
      partialSum C a coverOrder k =
        ∑ i : Fin C.card, if i.1 < k then a (coverOrder i) else 0 := by
    -- Specialize the guarded prefix identity to `λ = 0` at the shorter prefix.
    simpa using
      (prefixPenaltySum_eq
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        (lam := (0 : ℝ))
        (k := k)
        hk_card).symm
  have hh_sum :
      partialSum C a coverOrder h =
        ∑ i : Fin C.card, if i.1 < h then a (coverOrder i) else 0 := by
    -- Do the same for the longer prefix and compare the two guarded sums pointwise.
    simpa using
      (prefixPenaltySum_eq
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        (lam := (0 : ℝ))
        (k := h)
        hh_card).symm
  rw [hk_sum, hh_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hik : i.1 < k
  · have hih : i.1 < h := lt_of_lt_of_le hik hkh
    simp [hik, hih]
  · by_cases hih : i.1 < h
    · simp [hik, hih, ha_nonneg (coverOrder i)]
    · simp [hik, hih]

end

public section

namespace OrderedFlowCover

/-- Every finite real tuple admits a full-cover enumeration in which its coefficients
are antitone. -/
theorem existsAntitoneFullCoverOrder
    {t : ℕ} (a : Fin t → ℝ) :
    ∃ e : Fin (Finset.univ : Finset (Fin t)).card ≃ Fin t,
      enumerates Finset.univ e.toEmbedding ∧ Antitone (a ∘ e) := by
  have hcard : (Finset.univ : Finset (Fin t)).card = t := by
    simp
  let cardEquiv : Fin (Finset.univ : Finset (Fin t)).card ≃ Fin t :=
    finCongr hcard
  let sortEquiv : Equiv.Perm (Fin t) := Tuple.sort (OrderDual.toDual ∘ a)
  refine ⟨cardEquiv.trans sortEquiv, ?_, ?_⟩
  · -- Surjectivity of the equivalence identifies its range with the full cover.
    rw [enumerates, Equiv.coe_toEmbedding]
    simpa only [Finset.coe_univ] using Set.range_eq_univ.mpr (cardEquiv.trans sortEquiv).surjective
  · -- Sorting in the dual order is precisely descending order in `ℝ`.
    intro i j hij
    have hcast : cardEquiv i ≤ cardEquiv j := by
      exact_mod_cast hij
    have hmono := Tuple.monotone_sort (OrderDual.toDual ∘ a) hcast
    simp only [Function.comp_apply] at hmono
    simpa only [Function.comp_apply, Equiv.trans_apply, sortEquiv] using
      OrderDual.toDual_le_toDual.mp hmono

/-- Subtracting `k * lam` from the prefix at index `k` changes its successor increment
to the next weight minus `lam`. -/
theorem adjustedPartialSum_succ
    {n : ℕ} (a : Fin n → ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (lam : ℝ) (k : ℕ) :
    partialSum C a coverOrder (k + 1) - (k + 1 : ℝ) * lam =
      (partialSum C a coverOrder k - (k : ℝ) * lam) +
        (weight C a coverOrder (k + 1) - lam) := by
  -- Expand the next prefix once; the remaining identity is purely additive normalization.
  rw [partialSum_succ]
  ring

/-- If an antitone ordered cover has a coefficient strictly above `lam`, the last
position strictly above `lam` is a valid cut index. -/
theorem existsCutIndex_of_exists_gt
    {n : ℕ} (a : Fin n → ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (lam : ℝ)
    (hordered : Antitone fun i : Fin C.card ↦ a (coverOrder i))
    (hexists : ∃ i : Fin C.card, lam < a (coverOrder i)) :
    ∃ r, isCutIndex a C coverOrder lam r := by
  -- Count the strict superlevel set; antitonicity makes its last member the desired cut.
  let r := (Finset.univ.filter (fun i : Fin C.card ↦ lam < a (coverOrder i))).card
  have hr_pos : 1 ≤ r := by
    rw [Nat.one_le_iff_ne_zero]
    intro hr_zero
    rcases hexists with ⟨i, hi⟩
    have himem : i ∈ Finset.univ.filter (fun j : Fin C.card ↦ lam < a (coverOrder j)) := by
      simp [hi]
    have hempty : Finset.univ.filter (fun j : Fin C.card ↦ lam < a (coverOrder j)) = ∅ := by
      exact Finset.card_eq_zero.mp hr_zero
    rw [hempty] at himem
    simp at himem
  have hr_le : r ≤ C.card := by
    calc
      r ≤ (Finset.univ : Finset (Fin C.card)).card := by
        dsimp [r]
        exact Finset.card_filter_le
          (Finset.univ : Finset (Fin C.card))
          (fun i : Fin C.card ↦ lam < a (coverOrder i))
      _ = C.card := by simp
  refine ⟨r, hr_pos, hr_le, ?_, ?_⟩
  · have hpred_lt_r : r - 1 < r := Nat.pred_lt (Nat.ne_of_gt hr_pos)
    have hpred_lt_card : r - 1 < C.card := lt_of_lt_of_le hpred_lt_r hr_le
    have hentry :
        lam < a (coverOrder ⟨r - 1, hpred_lt_card⟩) := by
      apply (Tuple.lt_card_gt_iff_apply_gt_of_antitone hordered).1
      simpa [r] using hpred_lt_r
    have hweight :
        weight C a coverOrder r = a (coverOrder ⟨r - 1, hpred_lt_card⟩) := by
      have hweightPred := weight_succ C a coverOrder hpred_lt_card
      rw [Nat.sub_add_cancel hr_pos] at hweightPred
      exact hweightPred
    rwa [hweight]
  · intro h hrh hhcard
    have hpred_lt_h : h - 1 < h := Nat.pred_lt (Nat.ne_of_gt (lt_of_lt_of_le hr_pos hrh.le))
    have hpred_lt_card : h - 1 < C.card := lt_of_lt_of_le hpred_lt_h hhcard
    have hr_le_pred : r ≤ h - 1 := by
      omega
    have hnot : ¬ lam < a (coverOrder ⟨h - 1, hpred_lt_card⟩) := by
      intro hgt
      have hpred_lt_count :
          (⟨h - 1, hpred_lt_card⟩ : Fin C.card) <
            (Finset.univ.filter (fun i : Fin C.card ↦ lam < a (coverOrder i))).card :=
        (Tuple.lt_card_gt_iff_apply_gt_of_antitone hordered).2 hgt
      have hpred_lt_r : h - 1 < r := by
        simpa [r] using hpred_lt_count
      exact (not_lt_of_ge hr_le_pred) hpred_lt_r
    have hh_pos : 1 ≤ h := lt_of_lt_of_le hr_pos hrh.le
    have hweight :
        weight C a coverOrder h = a (coverOrder ⟨h - 1, hpred_lt_card⟩) := by
      have hweightPred := weight_succ C a coverOrder hpred_lt_card
      rw [Nat.sub_add_cancel hh_pos] at hweightPred
      exact hweightPred
    rw [hweight]
    exact le_of_not_gt hnot

end OrderedFlowCover

end
