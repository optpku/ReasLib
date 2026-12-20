/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Nat.Triangle
public import ReasLib.Analysis.Real.Decimal
public import Mathlib.NumberTheory.Real.Irrational

/-!
# A decimal with increasing blocks of zeros

The decimal digits of `decimalWithIncreasingZeroBlocks` are one at positive
triangular indices and zero elsewhere. Bounds on the decimal series verify that
its prefixes give the prescribed expansion. Given any proposed positive period,
a sufficiently late one is followed at that offset by a zero. This rules out
eventual periodicity, which every rational decimal expansion satisfies.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 1.5.
-/

open scoped BigOperators

@[expose] public section

/-- The decimal digit stream equal to one at positive triangular indices and zero elsewhere. -/
noncomputable def digitsInc : ℕ → Fin 10 :=
  fun n => by
    classical
    exact if ∃ k, n = Nat.triangle (k + 1) then (1 : Fin 10) else 0

/-- The digit at every positive triangular index is one. -/
lemma digitsInc_triangle (k : ℕ) : digitsInc (Nat.triangle (k + 1)) = 1 := by
  classical
  have h : ∃ k', Nat.triangle (k' + 1) = Nat.triangle (k + 1) := ⟨k, rfl⟩
  have h' : ∃ k', Nat.triangle (k + 1) = Nat.triangle (k' + 1) := by
    rcases h with ⟨k', hk'⟩
    exact ⟨k', hk'.symm⟩
  simp [digitsInc, h']

/-- The digit at an index that is not a positive triangular number is zero. -/
lemma digitsInc_zero {n : ℕ} (h : ¬ ∃ k, n = Nat.triangle (k + 1)) :
    digitsInc n = 0 := by
  classical
  simp [digitsInc, h]

/-- Every digit of the triangular-index stream is at most one. -/
lemma digitsInc_le_one (n : ℕ) : (digitsInc n : ℝ) ≤ 1 := by
  classical
  by_cases h : ∃ k, n = Nat.triangle (k + 1) <;> simp [digitsInc, h]

/-- For every starting index and every positive shift, a later triangular-index digit is one while its shifted digit is zero. -/
lemma digitsInc_nonperiodic_gap :
    ∀ N P, 0 < P → ∃ n ≥ N, digitsInc n = 1 ∧ digitsInc (n + P) = 0 := by
  intro N P hPpos
  classical
  -- Choose a triangular index well beyond `N` and `P`.
  let k := Nat.max N P
  have hkN : N ≤ k := Nat.le_max_left _ _
  have hkP : P ≤ k := Nat.le_max_right _ _
  let n := Nat.triangle (k + 1)
  have hk_le_n : k ≤ n := by
    dsimp [n]
    simpa using le_triangle_succ k
  have hnN : N ≤ n := le_trans hkN hk_le_n
  have hnp : digitsInc n = 1 := by
    dsimp [n]; simpa using digitsInc_triangle k
  -- Next triangular number is at distance `k + 2`.
  have hnext : Nat.triangle (k + 2) = n + k + 2 := by
    simp [n, Nat.triangle_succ', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hlt_next : n + P < Nat.triangle (k + 2) := by
    have hnk : n + P ≤ n + k := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using add_le_add_right hkP n
    have hlt : n + k < n + k + 2 := by nlinarith
    have hlt' : n + P < n + k + 2 := lt_of_le_of_lt hnk hlt
    simpa [hnext] using hlt'
  have hgt_prev : Nat.triangle (k + 1) < n + P := by
    have : n < n + P := by nlinarith
    simpa [n] using this
  have hno_triangle :
      ¬ ∃ t, n + P = Nat.triangle (t + 1) := by
    intro h
    rcases h with ⟨t, ht⟩
    have hgt : k + 1 < t + 1 := by
      have hlt' : Nat.triangle (k + 1) < Nat.triangle (t + 1) := by
        have hlt'' : Nat.triangle (k + 1) < Nat.triangle (k + 1) + P :=
          Nat.lt_add_of_pos_right hPpos
        have hrewrite : Nat.triangle (k + 1) + P = Nat.triangle (t + 1) := by
          simpa [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
        simpa [hrewrite] using hlt''
      exact (triangle_strictMono.lt_iff_lt).1 hlt'
    have hlt : t + 1 < k + 2 := by
      have hlt' : Nat.triangle (t + 1) < Nat.triangle (k + 2) := by
        simpa [ht] using hlt_next
      exact (triangle_strictMono.lt_iff_lt).1 hlt'
    have hle : t + 1 ≤ k + 1 := Nat.lt_succ_iff.mp hlt
    have hcontr : k + 1 < k + 1 := lt_of_lt_of_le hgt hle
    exact (lt_irrefl _ hcontr).elim
  have hnp_zero : digitsInc (n + P) = 0 := digitsInc_zero hno_triangle
  exact ⟨n, hnN, hnp, hnp_zero⟩

/-- The real number given by the decimal series with ones at positive triangular positions and zeros elsewhere. -/
noncomputable def decimalWithIncreasingZeroBlocks : ℝ :=
  ∑' n : ℕ, (digitsInc (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1)

/-- The triangular-index decimal series satisfies strict lower and closed upper decimal prefix bounds. -/
lemma decimalWithIncreasingZeroBlocks_bounds :
    decimalBoundsStrict digitsInc decimalWithIncreasingZeroBlocks := by
  classical
  -- Series terms for the decimal expansion.
  let f : ℕ → ℝ := fun m => (digitsInc (m + 1) : ℝ) / (10 : ℝ) ^ (m + 1)
  have hdef : decimalWithIncreasingZeroBlocks = ∑' m, f m := rfl
  -- Basic bounds on the terms.
  have hnonneg : ∀ m, 0 ≤ f m := by
    intro m
    have hpow : 0 ≤ (10 : ℝ) ^ (m + 1) := le_of_lt (pow_pos (by norm_num) _)
    have hpos : 0 ≤ (digitsInc (m + 1) : ℝ) := by positivity
    have : 0 ≤ (digitsInc (m + 1) : ℝ) / (10 : ℝ) ^ (m + 1) :=
      div_nonneg hpos hpow
    simpa [f] using this
  have hle_one : ∀ m, f m ≤ (1 : ℝ) / (10 : ℝ) ^ (m + 1) := by
    intro m
    have hpow : 0 < (10 : ℝ) ^ (m + 1) := pow_pos (by norm_num) _
    have hdigit : (digitsInc (m + 1) : ℝ) ≤ 1 := digitsInc_le_one (m + 1)
    have hpow' : 0 ≤ (10 : ℝ) ^ (m + 1) := le_of_lt hpow
    have : (digitsInc (m + 1) : ℝ) / (10 : ℝ) ^ (m + 1) ≤
        1 / (10 : ℝ) ^ (m + 1) := by
      have hmul :
          ((10 : ℝ) ^ (m + 1))⁻¹ * (digitsInc (m + 1) : ℝ) ≤
            ((10 : ℝ) ^ (m + 1))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hdigit (inv_nonneg.mpr hpow')
      simpa [div_eq_mul_inv, mul_comm] using hmul
    simpa [f] using this
  -- The geometric series bounds.
  have hgeom_base : Summable (fun m : ℕ => (1 : ℝ) / (10 : ℝ) ^ m) := by
    have hr : |(10 : ℝ)⁻¹| < 1 := by norm_num
    have h := summable_geometric_of_abs_lt_one hr
    simpa [one_div, inv_pow] using h
  have hgeom : Summable (fun m : ℕ => (1 : ℝ) / (10 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff (f := fun m : ℕ => (1 : ℝ) / (10 : ℝ) ^ m) 1).2 hgeom_base
  have hsum : Summable f := Summable.of_nonneg_of_le hnonneg hle_one hgeom
  refine ⟨?_, ?_⟩
  · -- Leading digit is `0`.
    have hfalse : ¬ ∃ k, 0 = Nat.triangle (k + 1) := by
      intro h
      rcases h with ⟨k, hk⟩
      have hpos : 0 < Nat.triangle (k + 1) := by
        have hkpos : 0 < k + 1 := Nat.succ_pos _
        have hnonneg : 0 ≤ Nat.triangle k := Nat.zero_le _
        nlinarith [Nat.triangle_succ' k]
      exact (ne_of_gt hpos) hk.symm
    exact digitsInc_zero hfalse
  · intro n
    -- Split the series at position `n`.
    have hsplit :
        decimalWithIncreasingZeroBlocks =
          decimalPrefix digitsInc n + ∑' m, f (m + n) := by
      calc
        decimalWithIncreasingZeroBlocks = ∑' m, f m := hdef
        _ = (Finset.range n).sum f + ∑' m, f (m + n) :=
          (Summable.sum_add_tsum_nat_add n hsum).symm
        _ = decimalPrefix digitsInc n + ∑' m, f (m + n) := by
          simp [decimalPrefix, f]
    -- The tail is strictly positive since there is a future `1`.
    have htail_pos : 0 < ∑' m, f (m + n) := by
      obtain ⟨j, hj, hj1, _⟩ := digitsInc_nonperiodic_gap (N := n + 1) (P := 1) (by decide)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hpos_term : 0 < f (m + n) := by
        have hpow : 0 < (10 : ℝ) ^ (m + n + 1) := pow_pos (by norm_num) _
        have hdig : digitsInc (m + n + 1) = 1 := by
          have hcomm : m + n + 1 = n + 1 + m := by ac_rfl
          simpa [hcomm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj1
        have hpos :
            0 < (digitsInc (m + n + 1) : ℝ) / (10 : ℝ) ^ (m + n + 1) := by
          have hdig' : (digitsInc (m + n + 1) : ℝ) = 1 := by
            simpa using congrArg (fun x : Fin 10 => (x : ℝ)) hdig
          have hdiv : 0 < (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) :=
            div_pos (by norm_num) hpow
          have hdiv' :
              (digitsInc (m + n + 1) : ℝ) / (10 : ℝ) ^ (m + n + 1) =
                (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) := by
            simp [hdig']
          exact hdiv'.symm ▸ hdiv
        simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpos
      have hshift_summable : Summable (fun i : ℕ => f (i + n)) :=
        hsum.comp_injective (by intro i j h; exact Nat.add_right_cancel h)
      have hsum_ge :
          (Finset.range (m + 1)).sum (fun i => f (i + n)) ≤ ∑' i, f (i + n) :=
        Summable.sum_le_tsum (s := Finset.range (m + 1))
          (hs := by
            intro i hi
            exact hnonneg (i + n)) hshift_summable
      have hterm_le :
          f (m + n) ≤ (Finset.range (m + 1)).sum (fun i => f (i + n)) :=
        by
          have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
          exact Finset.single_le_sum (fun i _ => hnonneg (i + n)) hmem
      have : f (m + n) ≤ ∑' i, f (i + n) := le_trans hterm_le hsum_ge
      exact lt_of_lt_of_le hpos_term this
    -- Upper bound on the tail via the geometric series.
    have htail_le :
        ∑' m, f (m + n) ≤ 1 / (10 : ℝ) ^ n := by
      -- Compare with the pure geometric tail.
      have hgeom_tail :
          Summable (fun m : ℕ => (1 : ℝ) / (10 : ℝ) ^ (m + n + 1)) :=
        hgeom.comp_injective (by intro i j h; exact Nat.add_right_cancel h)
      have hbound :
          ∀ m, f (m + n) ≤ (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) := fun m => hle_one (m + n)
      have hsum_tail : Summable (fun m : ℕ => f (m + n)) :=
        hsum.comp_injective (by intro i j h; exact Nat.add_right_cancel h)
      have htsum_le :
          ∑' m, f (m + n) ≤ ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) :=
        Summable.tsum_le_tsum hbound hsum_tail hgeom_tail
      have hgeom_eval :
          ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) =
            (1 / (10 : ℝ) ^ (n + 1)) * (10 / 9) := by
        have hr : |(10 : ℝ)⁻¹| < 1 := by norm_num
        have hgeom_sum_pow :
            ∑' m, ((10 : ℝ) ^ m)⁻¹ = (10 / 9 : ℝ) := by
          have h := tsum_geometric_of_abs_lt_one hr
          have h' : (1 - (10 : ℝ)⁻¹)⁻¹ = (10 / 9 : ℝ) := by norm_num
          have h'' : ∑' m, ((10 : ℝ)⁻¹) ^ m = (10 / 9 : ℝ) := h.trans h'
          simpa [inv_pow] using h''
        have hfun :
            (fun m : ℕ => ((10 : ℝ) ^ (m + n + 1))⁻¹) =
              fun m : ℕ => ((10 : ℝ) ^ (n + 1))⁻¹ * ((10 : ℝ) ^ m)⁻¹ := by
          funext m
          simp [pow_add, mul_comm, mul_assoc]
        have hsum_geom : Summable (fun m : ℕ => ((10 : ℝ) ^ m)⁻¹) := by
          simpa [inv_pow] using summable_geometric_of_abs_lt_one hr
        calc
          ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1)
              = ∑' m, ((10 : ℝ) ^ (n + 1))⁻¹ * ((10 : ℝ) ^ m)⁻¹ := by
                  simp [hfun, one_div]
          _ = ((10 : ℝ) ^ (n + 1))⁻¹ * ∑' m, ((10 : ℝ) ^ m)⁻¹ :=
                hsum_geom.tsum_mul_left _
          _ = (1 / (10 : ℝ) ^ (n + 1)) * (10 / 9) := by
                simp [one_div, hgeom_sum_pow]
      have hrewrite :
          (1 / (10 : ℝ) ^ (n + 1)) * (10 / 9) = (1 / 9) * (1 / (10 : ℝ) ^ n) := by
        calc
          (1 / (10 : ℝ) ^ (n + 1)) * (10 / 9)
              = (1 / (10 : ℝ) ^ n) * ((1 / 10) * (10 / 9)) := by
                  simp [pow_succ, one_div, mul_comm, mul_assoc]
          _ = (1 / (10 : ℝ) ^ n) * (1 / 9) := by norm_num
          _ = (1 / 9) * (1 / (10 : ℝ) ^ n) := by ring
      have hgeom_le :
          ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) ≤ 1 / (10 : ℝ) ^ n := by
        have hnonneg_pow : 0 ≤ 1 / (10 : ℝ) ^ n := by positivity
        have hgeom_val :
            ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1) =
              (1 / 9 : ℝ) * (1 / (10 : ℝ) ^ n) :=
          hgeom_eval.trans hrewrite
        calc
          ∑' m, (1 : ℝ) / (10 : ℝ) ^ (m + n + 1)
              = (1 / 9 : ℝ) * (1 / (10 : ℝ) ^ n) := hgeom_val
          _ ≤ 1 * (1 / (10 : ℝ) ^ n) := by
                have hle1 : (1 / 9 : ℝ) ≤ 1 := by norm_num
                exact mul_le_mul_of_nonneg_right hle1 hnonneg_pow
          _ = 1 / (10 : ℝ) ^ n := by ring
      exact le_trans htsum_le hgeom_le
    constructor
    · -- strict lower bound
      have htail_eq :
          ∑' m, f (m + n) =
            decimalWithIncreasingZeroBlocks - decimalPrefix digitsInc n := by
        have := hsplit
        linarith
      have hpos := htail_pos
      have hsub : decimalWithIncreasingZeroBlocks - decimalPrefix digitsInc n > 0 := by
        simpa [htail_eq] using hpos
      linarith
    · -- upper bound with the geometric tail
      linarith [hsplit, htail_le]

/-- The real number whose decimal digits are one at positive triangular positions and zero elsewhere is irrational. -/
theorem irrational_decimalWithIncreasingZeroBlocks :
    Irrational decimalWithIncreasingZeroBlocks := by
  classical
  -- Decimal bounds coming from the series definition.
  have hbounds_strict := decimalWithIncreasingZeroBlocks_bounds
  have hbounds :
      decimalBounds digitsInc decimalWithIncreasingZeroBlocks := by
    intro n
    have h := hbounds_strict.2 n
    exact ⟨le_of_lt h.1, h.2⟩
  have hpos : 0 < decimalWithIncreasingZeroBlocks :=
    (hbounds_strict.2 0).1
  have hone : decimalWithIncreasingZeroBlocks ≤ 1 := by
    have h := (hbounds_strict.2 0).2
    simpa [decimalPrefix, one_div] using h
  have hx : (decimalWithIncreasingZeroBlocks : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hpos, hone⟩
  intro hrat
  rcases hrat with ⟨q, hq⟩
  have hxq : (q : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by simpa [hq] using hx
  have hbounds_q : decimalBounds digitsInc (q : ℝ) := by simpa [hq] using hbounds
  -- Rational decimals are eventually periodic.
  obtain ⟨N, P, hNpos, hPpos, hper⟩ :=
    rational_decimal_digits_eventually_periodic q digitsInc hxq hbounds_q
  -- But our digits have arbitrarily long zero blocks, contradicting periodicity.
  obtain ⟨n, hnN, hn1, hn0⟩ := digitsInc_nonperiodic_gap N P hPpos
  have hcontr := hper hnN
  have hones : digitsInc n = (1 : Fin 10) := by simpa using hn1
  have hzeros : digitsInc (n + P) = (0 : Fin 10) := hn0
  have hneq : (1 : Fin 10) ≠ 0 := by decide
  have hcontr' : (1 : Fin 10) = 0 := by
    convert hcontr using 1 <;> simp [hones, hzeros]
  exact hneq hcontr'

end
