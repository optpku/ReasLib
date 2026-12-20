/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.PSeries

/-!
# Square tails and absolute summability

Eventual decay of the tail sum of squares at a rate `k^(-(1 + ε))`, with
`ε > 0`, implies absolute summability by weighted square estimates and
Cauchy–Schwarz. Consequently, a sequence that fails absolute summability has
square tails at least this large at infinitely many positive indices.

When each squared term is bounded by the decrement of a nonnegative sequence,
telescoping bounds the square tail by that sequence's current value. This gives
the same infinitely frequent lower bound for the controlling sequence.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

/-- If only finitely many positive indices have a square tail at least the specified power,
then every sufficiently large square tail is strictly below that power. -/
public lemma eventually_tail_sq_lt_of_not_infinite
    {a : ℕ → ℝ} {ε : ℝ}
    (hfinite :
      ¬ Set.Infinite
        {k : ℕ |
          0 < k ∧
            ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
              ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)}) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) := by
  let good : Set ℕ := {k : ℕ |
    0 < k ∧
      ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)}
  have hnotfreq : ¬ ∃ᶠ k : ℕ in Filter.atTop, k ∈ good := by
    simpa [good, Nat.frequently_atTop_iff_infinite] using hfinite
  have hevent : ∀ᶠ k : ℕ in Filter.atTop, ¬ k ∈ good := by
    simpa [Filter.Frequently] using hnotfreq
  have hpos : ∀ᶠ k : ℕ in Filter.atTop, 0 < k := Nat.eventually_pos
  have hcombined : ∀ᶠ k : ℕ in Filter.atTop, 0 < k ∧ ¬ k ∈ good := hpos.and hevent
  rcases Filter.mem_atTop_sets.mp hcombined with ⟨K, hK⟩
  refine ⟨K, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (hK K le_rfl).1
  · intro k hk
    have hk' := hK k hk
    have hkpos : 0 < k := hk'.1
    have hknot : ¬ k ∈ good := hk'.2
    dsimp [good] at hknot
    have hnotge :
        ¬ ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
          ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) := by
      intro hge
      have hgood : k ∈ good := And.intro hkpos hge
      exact hknot hgood
    exact lt_of_not_ge hnotge

/-- A strict extended-real bound on a square tail gives the same strict bound on its real sum. -/
public lemma real_tail_sq_lt_of_ennreal_tail_sq_lt
    {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (_hr : 0 ≤ r)
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r) :
    ∑' n : ℕ, (a (n + k)) ^ 2 < r := by
  let b : ℕ → NNReal := fun n ↦ ⟨(a (n + k)) ^ 2, sq_nonneg (a (n + k))⟩
  have htail_ne_top :
      ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) ≠ (⊤ : ENNReal) := ne_top_of_lt htail
  have hb_tsum_ne_top : (∑' n : ℕ, (b n : ENNReal)) ≠ (⊤ : ENNReal) := by
    simpa [b, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg (a (_ + k)))] using! htail_ne_top
  have hb_summable : Summable b := ENNReal.tsum_coe_ne_top_iff_summable.mp hb_tsum_ne_top
  have hsummable : Summable (fun n : ℕ ↦ (a (n + k)) ^ 2) := by
    simpa [b] using! (NNReal.summable_coe.2 hb_summable)
  have htail_toReal :
      ENNReal.toReal (∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)) < r := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt htail_ne_top).1 htail
  have htail_toReal_eq :
      ENNReal.toReal (∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)) =
        ∑' n : ℕ, (a (n + k)) ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg (a (n + k))) hsummable]
    exact ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ sq_nonneg (a (n + k)))
  simpa [htail_toReal_eq] using htail_toReal

/-- A square tail with a strict finite extended-real bound is summable as a real series. -/
public lemma summable_shifted_sq_of_ennreal_tail_lt
    {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r) :
    Summable (fun n ↦ (a (n + k)) ^ 2) := by
  let b : ℕ → NNReal := fun n ↦ ⟨(a (n + k)) ^ 2, sq_nonneg (a (n + k))⟩
  have htail_ne_top :
      ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) ≠ (⊤ : ENNReal) := ne_top_of_lt htail
  have hb_tsum_ne_top : (∑' n : ℕ, (b n : ENNReal)) ≠ (⊤ : ENNReal) := by
    simpa [b, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg (a (_ + k)))] using! htail_ne_top
  have hb_summable : Summable b := ENNReal.tsum_coe_ne_top_iff_summable.mp hb_tsum_ne_top
  simpa [b] using! (NNReal.summable_coe.2 hb_summable)

/-- The sum of squares weighted by the normalized difference of endpoint powers is bounded
by the corresponding sum weighted by partial sums of powers. -/
public lemma weighted_square_interval_lower_bound
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (_hm : K ≤ m) :
    Finset.sum (Finset.Ico K (m + 1))
      (fun n ↦
        ((((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) * (a n) ^ 2)) ≤
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) := by
  refine Finset.sum_le_sum ?_
  intro n hn
  rcases Finset.mem_Ico.mp hn with ⟨hKn, _⟩
  have hsquare : 0 ≤ (a n) ^ 2 := sq_nonneg _
  have hbase :=
    rpow_sum_Ico_lower_bound (δ := δ) hδ (K := K) (n := n) hKn
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (mul_le_mul_of_nonneg_right hbase hsquare)

/-- A power-weighted square sum is bounded by the corresponding iterated power sum
multiplied by `1 + δ`, together with the correction at the left endpoint. -/
public lemma weighted_square_partial_sum_le_double_sum_add_correction
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (hm : K ≤ m) :
    Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤
      (1 + δ) *
          (Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ))) +
        (K : ℝ) ^ (1 + δ) *
          Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) := by
  have hOnePlusδ_pos : 0 < 1 + δ := by
    linarith
  have hScaled' :
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2)) ≤
        (1 + δ) *
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hKn, _⟩
    have hsquare : 0 ≤ (a n) ^ 2 := sq_nonneg _
    have hbase :=
      rpow_sum_Ico_lower_bound (δ := δ) hδ (K := K) (n := n) hKn
    have hscaled_base :
        (n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ) ≤
          (1 + δ) * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
      calc
        (n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ) =
            (1 + δ) * (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) := by
              field_simp [hOnePlusδ_pos.ne']
        _ ≤ (1 + δ) * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hbase hOnePlusδ_pos.le
    calc
      ((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2 ≤
          ((1 + δ) * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) * (a n) ^ 2 := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              (mul_le_mul_of_nonneg_right hscaled_base hsquare)
      _ = (1 + δ) *
            ((a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) := by
            ring
  have hDecomp :
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) =
        Finset.sum (Finset.Ico K (m + 1))
          (fun n ↦ (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2)) +
          (K : ℝ) ^ (1 + δ) *
            Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) := by
    calc
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) =
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦
              (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2) +
                ((K : ℝ) ^ (1 + δ) * (a n) ^ 2)) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ =
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2)) +
            Finset.sum (Finset.Ico K (m + 1))
              (fun n ↦ (K : ℝ) ^ (1 + δ) * (a n) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ =
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) * (a n) ^ 2)) +
            (K : ℝ) ^ (1 + δ) *
              Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) := by
            rw [Finset.mul_sum]
  rw [hDecomp]
  exact add_le_add hScaled' le_rfl

/-- Strict square-tail decay with exponent `-(1 + 2 * δ)` bounds the finite iterated sum
weighted by `k ^ δ` by the corresponding sum of `k ^ (-(1 + δ))`. -/
public lemma double_sum_upper_bound_of_ennreal_tail_decay
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1))
        (fun k ↦ (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2)) ≤
        Finset.sum (Finset.Ico K (m + 1)) (fun k ↦ (k : ℝ) ^ (-(1 + δ))) := by
  intro m hm
  refine Finset.sum_le_sum ?_
  intro k hk
  rcases Finset.mem_Ico.mp hk with ⟨hkK, _⟩
  have hk_one : 1 ≤ k := le_trans hK hkK
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk_one)
  have hsummable :
      Summable (fun n : ℕ ↦ (a (n + k)) ^ 2) :=
    summable_shifted_sq_of_ennreal_tail_lt (a := a) (k := k) (r := (k : ℝ) ^ (-(1 + 2 * δ)))
      (hTail k hkK)
  have hfinite_le_tsum :
      Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        ∑' n : ℕ, (a (n + k)) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [add_comm, add_left_comm, add_assoc] using
      hsummable.sum_le_tsum (Finset.range (m + 1 - k)) (fun n _ ↦ sq_nonneg _)
  have htail_real :
      ∑' n : ℕ, (a (n + k)) ^ 2 < (k : ℝ) ^ (-(1 + 2 * δ)) :=
    real_tail_sq_lt_of_ennreal_tail_sq_lt
      (a := a) (k := k) (r := (k : ℝ) ^ (-(1 + 2 * δ)))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hTail k hkK)
  have hkδ_nonneg : 0 ≤ (k : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg k) δ
  calc
    (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (k : ℝ) ^ δ * ∑' n : ℕ, (a (n + k)) ^ 2 :=
      mul_le_mul_of_nonneg_left hfinite_le_tsum hkδ_nonneg
    _ ≤ (k : ℝ) ^ δ * (k : ℝ) ^ (-(1 + 2 * δ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt htail_real) hkδ_nonneg
    _ = (k : ℝ) ^ (-(1 + δ)) := by
      rw [← Real.rpow_add hk_pos]
      congr 1
      ring

/-- Strict square-tail decay bounds each square sum starting at `K`, multiplied by
`K ^ (1 + δ)`, by `K ^ (-δ)`. -/
public lemma square_tail_correction_bound_at_K
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∀ m ≥ K,
      (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (K : ℝ) ^ (-δ) := by
  intro m hm
  have hK_pos : 0 < (K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hsummable :
      Summable (fun n : ℕ ↦ (a (n + K)) ^ 2) :=
    summable_shifted_sq_of_ennreal_tail_lt (a := a) (k := K) (r := (K : ℝ) ^ (-(1 + 2 * δ)))
      (hTail K le_rfl)
  have hfinite_le_tsum :
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        ∑' n : ℕ, (a (n + K)) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [add_comm, add_left_comm, add_assoc] using
      hsummable.sum_le_tsum (Finset.range (m + 1 - K)) (fun n _ ↦ sq_nonneg _)
  have htail_real :
      ∑' n : ℕ, (a (n + K)) ^ 2 < (K : ℝ) ^ (-(1 + 2 * δ)) :=
    real_tail_sq_lt_of_ennreal_tail_sq_lt
      (a := a) (k := K) (r := (K : ℝ) ^ (-(1 + 2 * δ)))
      (Real.rpow_nonneg (Nat.cast_nonneg K) _) (hTail K le_rfl)
  have hKpow_nonneg : 0 ≤ (K : ℝ) ^ (1 + δ) :=
    Real.rpow_nonneg (Nat.cast_nonneg K) _
  calc
    (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (K : ℝ) ^ (1 + δ) * ∑' n : ℕ, (a (n + K)) ^ 2 :=
      mul_le_mul_of_nonneg_left hfinite_le_tsum hKpow_nonneg
    _ ≤ (K : ℝ) ^ (1 + δ) * (K : ℝ) ^ (-(1 + 2 * δ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt htail_real) hKpow_nonneg
    _ = (K : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hK_pos]
      congr 1
      ring

/-- Strict square-tail decay with exponent `-(1 + 2 * δ)`, for positive `δ`, implies
uniform boundedness of the partial square sums weighted by `n ^ (1 + δ)`. -/
public lemma weighted_square_partial_sums_bounded_of_ennreal_tail_decay
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∃ C : ℝ, ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤ C := by
  have hOnePlusδ_pos : 0 < 1 + δ := by
    linarith
  have hInvBase : Summable (fun n : ℕ ↦ (((n : ℝ) ^ (1 + δ))⁻¹)) := by
    exact (Real.summable_nat_rpow_inv).2 (by linarith)
  have hInvShift :
      Summable (fun n : ℕ ↦ ((((n + K : ℕ) : ℝ) ^ (1 + δ))⁻¹)) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (summable_nat_add_iff
        (f := fun n : ℕ ↦ (((n : ℝ) ^ (1 + δ))⁻¹)) K).2 hInvBase
  have hInv :
      Summable (fun n : ℕ ↦ (((n + K : ℕ) : ℝ) ^ (-(1 + δ)))) := by
    exact hInvShift.congr fun n ↦ by
      rw [Real.rpow_neg (by positivity : 0 ≤ (((n + K : ℕ) : ℝ)))]
  refine ⟨(1 + δ) * (∑' n : ℕ, (((n + K : ℕ) : ℝ) ^ (-(1 + δ)))) + (K : ℝ) ^ (-δ), ?_⟩
  intro m hm
  have hComm :
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) =
        Finset.sum (Finset.Ico K (m + 1))
          (fun k ↦ (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2)) := by
    calc
      Finset.sum (Finset.Ico K (m + 1))
          (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) =
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ ∑ k ∈ Finset.Ico K (n + 1), (k : ℝ) ^ δ * (a n) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          calc
            (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) =
                ∑ k ∈ Finset.Ico K (n + 1), (a n) ^ 2 * (k : ℝ) ^ δ := by
                  rw [Finset.mul_sum]
            _ =
                ∑ k ∈ Finset.Ico K (n + 1), (k : ℝ) ^ δ * (a n) ^ 2 := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  ring
      _ =
          Finset.sum (Finset.Ico K (m + 1))
            (fun k ↦ ∑ n ∈ Finset.Ico k (m + 1), (k : ℝ) ^ δ * (a n) ^ 2) := by
          simpa using
            (Finset.sum_Ico_Ico_comm K (m + 1) (fun k n ↦ (k : ℝ) ^ δ * (a n) ^ 2)).symm
      _ =
          Finset.sum (Finset.Ico K (m + 1))
            (fun k ↦ (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [← Finset.mul_sum]
  have hMainBound :=
    weighted_square_partial_sum_le_double_sum_add_correction
      (a := a) (δ := δ) hδ (K := K) (m := m) hm
  have hDouble :
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) ≤
        Finset.sum (Finset.Ico K (m + 1)) (fun k ↦ (k : ℝ) ^ (-(1 + δ))) := by
    rw [hComm]
    exact double_sum_upper_bound_of_ennreal_tail_decay
      (a := a) (δ := δ) hδ hK hTail m hm
  have hCorrection :
      (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (K : ℝ) ^ (-δ) :=
    square_tail_correction_bound_at_K (a := a) (δ := δ) hδ hK hTail m hm
  have hInvPartial :
      Finset.sum (Finset.Ico K (m + 1)) (fun k ↦ (k : ℝ) ^ (-(1 + δ))) ≤
        ∑' n : ℕ, (((n + K : ℕ) : ℝ) ^ (-(1 + δ))) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [add_comm, add_left_comm, add_assoc] using
      hInv.sum_le_tsum (Finset.range (m + 1 - K))
        (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (n + K)) _)
  have hScaledDouble :
      (1 + δ) *
          Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) ≤
        (1 + δ) * ∑' n : ℕ, (((n + K : ℕ) : ℝ) ^ (-(1 + δ))) := by
    exact mul_le_mul_of_nonneg_left (hDouble.trans hInvPartial) hOnePlusδ_pos.le
  calc
    Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤
        (1 + δ) *
            Finset.sum (Finset.Ico K (m + 1))
              (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) +
          (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) :=
      hMainBound
    _ ≤ (1 + δ) * ∑' n : ℕ, (((n + K : ℕ) : ℝ) ^ (-(1 + δ))) + (K : ℝ) ^ (-δ) :=
      add_le_add hScaledDouble hCorrection

/-- Every finite sum of absolute values at positive indices is bounded by the product
of square roots of the square sum weighted by `n ^ (1 + δ)` and the reciprocal-weight sum. -/
public lemma shifted_finite_cauchy_schwarz_abs_bound
    {a : ℕ → ℝ} {δ : ℝ} (m : ℕ) :
    Finset.sum (Finset.range m) (fun i ↦ |a (i + 1)|) ≤
      Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)) *
        Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))) := by
  have hcs :
      Finset.sum (Finset.range m)
        (fun i ↦
          Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2) *
            Real.sqrt (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) ≤
        Real.sqrt
            (Finset.sum (Finset.range m)
              (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)) *
          Real.sqrt
            (Finset.sum (Finset.range m)
              (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))) := by
    simpa using
      Real.sum_sqrt_mul_sqrt_le
      (s := Finset.range m)
      (f := fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)
      (g := fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))
      (fun i ↦ by positivity)
      (fun i ↦ by positivity)
  have hleft :
      Finset.sum (Finset.range m)
        (fun i ↦
          Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2) *
            Real.sqrt (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) =
        Finset.sum (Finset.range m) (fun i ↦ |a (i + 1)|) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hbase_pos : 0 < (((i + 1 : ℕ) : ℝ)) := by positivity
    have hweight_nonneg :
        0 ≤ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2 := by positivity
    have hcancel :
        (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))) = 1 := by
      have hsum : (1 + δ) + (-(1 + δ)) = 0 := by
        ring
      rw [← Real.rpow_add hbase_pos, hsum, Real.rpow_zero]
    calc
      Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2) *
          Real.sqrt (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))) =
          Real.sqrt
            ((((i + 1 : ℕ) : ℝ) ^ (1 + δ) * (a (i + 1)) ^ 2) *
              (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) := by
            rw [Real.sqrt_mul hweight_nonneg]
      _ = Real.sqrt ((a (i + 1)) ^ 2 * 1) := by
            have hreassoc :
                ((((i + 1 : ℕ) : ℝ) ^ (1 + δ) * (a (i + 1)) ^ 2) *
                    (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) =
                  (a (i + 1)) ^ 2 *
                    ((((i + 1 : ℕ) : ℝ) ^ (1 + δ)) *
                      (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) := by
              ac_rfl
            rw [hreassoc, hcancel]
      _ = |a (i + 1)| := by rw [mul_one, Real.sqrt_sq_eq_abs]
  rw [hleft] at hcs
  exact hcs

/-- For positive `δ`, summability of the square series weighted by `n ^ (1 + δ)` implies
absolute summability of the original real sequence. -/
public lemma summable_abs_of_summable_weighted_sq
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hWeighted : Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2)) :
    Summable (fun n ↦ |a n|) := by
  have hWeightedShift :
      Summable
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (n + 1)) ^ 2) := by
    simpa using
      (summable_nat_add_iff
        (f := fun n : ℕ ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) 1).2 hWeighted
  have hInv :
      Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) := by
    have hInvBase : Summable (fun n : ℕ ↦ (((n : ℝ) ^ (1 + δ))⁻¹)) := by
      exact (Real.summable_nat_rpow_inv).2 (by linarith)
    have hInvShift :
        Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹)) := by
      simpa using
        (summable_nat_add_iff
          (f := fun n : ℕ ↦ (((n : ℝ) ^ (1 + δ))⁻¹)) 1).2 hInvBase
    exact hInvShift.congr fun n ↦ by
      rw [Real.rpow_neg (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ)))]
  have hShiftedAbs :
      Summable (fun n : ℕ ↦ |a (n + 1)|) := by
    refine summable_of_sum_range_le
      (c :=
        Real.sqrt
            (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (n + 1)) ^ 2) *
          Real.sqrt
            (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)))))
      (fun n ↦ abs_nonneg _) ?_
    intro m
    calc
      Finset.sum (Finset.range m) (fun i ↦ |a (i + 1)|) ≤
          Real.sqrt
              (Finset.sum (Finset.range m)
                (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)) *
            Real.sqrt
              (Finset.sum (Finset.range m)
                (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))) :=
        shifted_finite_cauchy_schwarz_abs_bound (a := a) (δ := δ) m
      _ ≤
          Real.sqrt
              (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (n + 1)) ^ 2) *
            Real.sqrt
              (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.sqrt_le_sqrt <|
            hWeightedShift.sum_le_tsum
              (Finset.range m) (fun n _ ↦ by positivity)
        · exact Real.sqrt_le_sqrt <|
            hInv.sum_le_tsum
              (Finset.range m) (fun n _ ↦ by positivity)
  simpa [add_comm] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ |a n|) 1).1 hShiftedAbs

/-- Strict square-tail decay with exponent `-(1 + 2 * δ)` beyond a positive cutoff,
for positive `δ`, implies absolute summability of the real sequence. -/
public lemma summable_abs_of_eventually_sq_tail_decay
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    Summable (fun n ↦ |a n|) := by

  obtain ⟨C, hC⟩ :=
    weighted_square_partial_sums_bounded_of_ennreal_tail_decay
      (a := a) hδ hK hTail
  let weighted : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2
  have hWeightedTail : Summable (fun n : ℕ ↦ weighted (n + K)) := by
    refine summable_of_sum_range_le (c := C) (fun n ↦ by
      dsimp [weighted]
      positivity) ?_
    intro m
    calc
      Finset.sum (Finset.range m) (fun i ↦ weighted (i + K)) ≤
          Finset.sum (Finset.range (m + 1)) (fun i ↦ weighted (i + K)) := by
            rw [Finset.sum_range_succ]
            exact le_add_of_nonneg_right (by
              dsimp [weighted]
              positivity)
      _ = Finset.sum (Finset.Ico K (K + m + 1)) weighted := by
            rw [Finset.sum_Ico_eq_sum_range]
            simp [weighted, add_assoc, add_comm, add_left_comm]
      _ ≤ C := by
            simpa [weighted, add_assoc, add_comm, add_left_comm] using
              hC (K + m) (le_add_of_nonneg_right (Nat.zero_le m))
  have hWeighted :
      Summable weighted := (summable_nat_add_iff (f := weighted) K).1 hWeightedTail
  exact summable_abs_of_summable_weighted_sq (a := a) hδ hWeighted

/-- For a real sequence that is not absolutely summable and every positive `ε`, infinitely
many positive indices have extended-real square tail at least `k ^ (-(1 + ε))`. -/
public theorem tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs
    {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite
      {k : ℕ |
        0 < k ∧
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
            ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)} := by
  classical
  by_contra hfinite
  obtain ⟨K, hK, hTailENN⟩ :=
    eventually_tail_sq_lt_of_not_infinite (a := a) (ε := ε) hfinite
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hTwoδ : 2 * δ = ε := by
    dsimp [δ]
    ring
  have hSummableAbs : Summable (fun n ↦ |a n|) := by
    refine summable_abs_of_eventually_sq_tail_decay hδ hK ?_
    intro k hk
    simpa [hTwoδ] using hTailENN k hk
  exact ha hSummableAbs

/-- For a real sequence that is not absolutely summable and every positive `ε`, the
extended-real square tail is at least `k ^ (-(1 + ε))` frequently at positive indices. -/
public theorem tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs
    {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in Filter.atTop,
      0 < k ∧
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
          ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) := by
  rw [Filter.frequently_atTop']
  intro m
  obtain ⟨k, hk, hmk⟩ :=
    (tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs ha hε).exists_gt m
  exact ⟨k, hmk, hk⟩

/-- If the square of each term of `s` is at most the corresponding decrement of a
nonnegative sequence `g`, the extended-real square tail starting at `k` is at most `g k`. -/
public theorem tsum_ofReal_sq_le_ofReal_of_sq_le_drop
    {s g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hdrop : ∀ k, (s k) ^ (2 : ℕ) ≤ g k - g (k + 1)) (k : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal ((s (n + k)) ^ (2 : ℕ))) ≤ ENNReal.ofReal (g k) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (s (n + k)) ^ (2 : ℕ) := fun n ↦ sq_nonneg _
  have hpartial : ∀ m : ℕ, (∑ n ∈ Finset.range m, (s (n + k)) ^ (2 : ℕ)) ≤ g k := by
    intro m
    calc
      (∑ n ∈ Finset.range m, (s (n + k)) ^ (2 : ℕ)) ≤
          ∑ n ∈ Finset.range m, (g (n + k) - g ((n + 1) + k)) :=
        Finset.sum_le_sum fun n _ ↦ by simpa only [Nat.add_right_comm] using hdrop (n + k)
      _ = g k - g (m + k) := by
        simpa only [Nat.zero_add] using Finset.sum_range_sub' (fun n ↦ g (n + k)) m
      _ ≤ g k := sub_le_self _ (hg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (summable_of_sum_range_le hnonneg hpartial)]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le hnonneg hpartial)

/-- If a nonnegative sequence `g` decreases at each step by at least the square of the
corresponding term of a real sequence that is not absolutely summable, then for every
positive `ε` there are infinitely many positive indices `k` with `k ^ (-(1 + ε)) ≤ g k`. -/
public theorem gap_ge_rpow_neg_infinitely_often_of_sq_le_drop
    {s g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hdrop : ∀ k, (s k) ^ (2 : ℕ) ≤ g k - g (k + 1))
    (hs : ¬ Summable (fun n ↦ |s n|)) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {k : ℕ | 0 < k ∧ ((k : ℝ) ^ (-(1 + ε))) ≤ g k} := by
  refine (tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs hs hε).mono ?_
  intro k hk
  exact ⟨hk.1, (ENNReal.ofReal_le_ofReal_iff (hg k)).mp
    (hk.2.trans (tsum_ofReal_sq_le_ofReal_of_sq_le_drop hg hdrop k))⟩
