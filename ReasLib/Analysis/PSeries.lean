/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang, Yifan Bai, Wanli Ma, ReasBook
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.PSeries
public import ReasLib.Analysis.SpecialFunctions.Pow
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import ReasLib.Analysis.Asymptotics.TailSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.MetricSpace.Bounded

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Power series tails and reciprocal sums

Integral comparison bounds the error between a discrete real-power sum and
its integral over a finite block or an infinite tail. For `s > 1`, the
tail of the series with terms `n⁻ˢ` is asymptotic to
`(s - 1)⁻¹ * j ^ (1 - s)` at starting index `j`. The comparison also
gives summability thresholds and tail asymptotics for powers of a sequence
with a known power-law equivalent.

The harmonic partial sums are unbounded. The reciprocal-square series
converges, with explicit upper and lower bounds obtained from a partial sum
and an estimate of its remaining tail.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 12.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.1,
  and Chapter 5, Section 5.5.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

open scoped BigOperators
open Bornology

@[expose] public section

/-- The sequence of partial sums of reciprocal squares of positive natural numbers has bounded range. -/
theorem one_div_nat_sq_partialSums_isBounded :
    IsBounded
      (Set.range (fun m : ℕ ↦ ∑ n ∈ Finset.range m, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
  have hsummable : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hshifted : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
    (summable_nat_add_iff 1).2 hsummable
  simpa using hshifted.hasSum.tendsto_sum_nat.cauchySeq.isBounded_range

/-- The harmonic sums over the first `n + 1` reciprocal successors are monotone and have no upper bound. -/
theorem Real.harmonic_partial_sums_unbounded :
    Monotone
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) ∧
      ¬ BddAbove (Set.range
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1)))) := by
  classical
  set s : ℕ → ℝ :=
    fun n => Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))
  have hs_mono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    have hsucc :
        s (n + 1) = s n + (1 : ℝ) / (n + 2) := by
      have h :=
        (Finset.sum_range_succ (n := n + 1)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
      -- rewrite the sums in terms of `s`
      have hrewrite : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
      simpa [s, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        one_div, hrewrite] using h
    have hpos : 0 ≤ (1 : ℝ) / (n + 2) := by
      have hpos' : 0 < (n + 2 : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
      exact div_nonneg (by norm_num) hpos'.le
    have hle : s n ≤ s n + (1 : ℝ) / (n + 2) := by linarith
    simpa [hsucc] using hle
  refine ⟨?_, ?_⟩
  · simpa [s] using hs_mono
  · intro hB
    rcases hB with ⟨B, hB⟩
    -- consider the unshifted partial sums
    let t : ℕ → ℝ :=
      fun n => Finset.sum (Finset.range n) (fun k : ℕ => (1 : ℝ) / (k + 1))
    have ht : Filter.Tendsto t Filter.atTop Filter.atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hB1 := (Filter.tendsto_atTop.1 ht) (B + 1)
    rcases (Filter.eventually_atTop.1 hB1) with ⟨N, hN⟩
    have hge_t : B + 1 ≤ t N := hN N (le_rfl)
    have hsum_s :
        s N = t N + (1 : ℝ) / (N + 1) := by
      have h :=
        (Finset.sum_range_succ (n := N)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
      simpa [s, t, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    have hpos : 0 ≤ (1 : ℝ) / (N + 1) := by
      have hpos' : 0 < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
      exact div_nonneg (by norm_num) hpos'.le
    have hge_s : B + 1 ≤ s N := by
      have hle : t N ≤ s N := by linarith [hsum_s]
      exact le_trans hge_t hle
    have hcontr := hB (Set.mem_range_self N)
    linarith

end

public section

open Filter
open scoped Asymptotics

namespace Real

/-- For `q < -1` and a positive natural endpoint `N`, the discrete real-power tail
exceeds its integral over `(N, ∞)` by a nonnegative amount at most `N ^ q`. -/
theorem rpowTail_error {q : ℝ} (hq : q < -1) (N : ℕ) (hN : 0 < N) :
    0 ≤ (∑' n : ℕ, ((n + N : ℕ) : ℝ) ^ q) -
        (-(N : ℝ) ^ (q + 1) / (q + 1)) ∧
      (∑' n : ℕ, ((n + N : ℕ) : ℝ) ^ q) -
        (-(N : ℝ) ^ (q + 1) / (q + 1)) ≤ (N : ℝ) ^ q := by
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqnonpos : q ≤ 0 := by
    linarith
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ q) (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hNreal.trans_le hx) hxy hqnonpos
  have hnonneg : ∀ x ∈ Set.Ioi (N : ℝ), 0 ≤ x ^ q := by
    intro x hx
    exact Real.rpow_nonneg (hNreal.trans hx).le q
  have hintegrable : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ q) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hq hNreal
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ q) := Real.summable_nat_rpow.mpr hq
  have hshift : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ q) :=
    (summable_nat_add_iff N).mpr hsum
  have hsplit : (∑' n : ℕ, ((n + N : ℕ) : ℝ) ^ q) =
      (N : ℝ) ^ q + ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ q := by
    simpa only [Nat.zero_add, Nat.add_right_comm] using hshift.tsum_eq_zero_add
  have hlower := hanti.integral_le_tsum_comp_add N hsum hnonneg
  have hupper := hanti.tsum_comp_add_le_integral N hintegrable hnonneg
  rw [integral_Ioi_rpow_of_lt hq hNreal] at hlower hupper
  constructor
  · linarith
  · linarith

section

open scoped Topology

/-- For `q > 1` and a positive natural cutoff `m`, the sum of `n ^ (-q)` for
`n > m` is at most `m ^ (1 - q) / (q - 1)` and falls short by at most `m ^ (-q)`. -/
theorem tsum_nat_add_succ_rpow_bounds {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ (1 - q) / (q - 1) - (m : ℝ) ^ (-q) ≤
      ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q) ∧
    (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) ≤
      (m : ℝ) ^ (1 - q) / (q - 1) := by
  have hneg : -q < -1 := by linarith
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-q)) := Real.summable_nat_rpow.mpr hneg
  have hshift : Summable (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ (-q)) :=
    (summable_nat_add_iff m).mpr hs
  have hsplit : (∑' k : ℕ, ((k + m : ℕ) : ℝ) ^ (-q)) =
      (m : ℝ) ^ (-q) + ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q) := by
    simpa only [Nat.zero_add, Nat.add_right_comm] using hshift.tsum_eq_zero_add
  have hIntegral : -(m : ℝ) ^ (-q + 1) / (-q + 1) = (m : ℝ) ^ (1 - q) / (q - 1) := by
    have hPower : (m : ℝ) ^ (-q + 1) = (m : ℝ) ^ (1 - q) := by
      congr 1
      ring
    rw [hPower, show -q + 1 = -(q - 1) by ring, div_neg, neg_div, neg_neg]
  have h := Real.rpowTail_error hneg m hm
  rw [hsplit, hIntegral] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For `q > 1`, the sum of `n ^ (-q)` for `n > m`, divided by `m ^ (1 - q)`,
tends to `1 / (q - 1)`. For positive `m`, the normalized shortfall is at most `1 / m`. -/
theorem tendsto_tsum_nat_add_succ_rpow_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun m : ℕ ↦ (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) /
      (m : ℝ) ^ (1 - q)) atTop (𝓝 (1 / (q - 1))) := by
  have hInv : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m : ℕ ↦ 1 / (q - 1) - 1 / (m : ℝ))
    (h := fun _ : ℕ ↦ 1 / (q - 1))
    (by simpa using tendsto_const_nhds.sub hInv) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have h := div_le_div_of_nonneg_right (tsum_nat_add_succ_rpow_bounds hq hm).1
      (Real.rpow_nonneg hmreal.le (1 - q))
    have heq : (m : ℝ) ^ (-q) / (m : ℝ) ^ (1 - q) = 1 / (m : ℝ) := by
      rw [show 1 - q = -q + 1 by ring, Real.rpow_add_one hmreal.ne']
      field_simp
    have heq' : ((m : ℝ) ^ (1 - q) / (q - 1)) / (m : ℝ) ^ (1 - q) = 1 / (q - 1) := by
      field_simp
    rwa [sub_div, heq', heq] at h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have h := div_le_div_of_nonneg_right (tsum_nat_add_succ_rpow_bounds hq hm).2
      (Real.rpow_nonneg hmreal.le (1 - q))
    have heq : ((m : ℝ) ^ (1 - q) / (q - 1)) / (m : ℝ) ^ (1 - q) = 1 / (q - 1) := by
      field_simp
    rwa [heq] at h

end

/-- For `q < -1` and natural endpoints `0 < A ≤ B`, the real-power
sum over `[A, B)` differs from the integral between its endpoints by at most
`A ^ q`. The bound follows by subtracting the two controlled infinite tails. -/
theorem rpowSegment_abs_error {q : ℝ} (hq : q < -1) (A B : ℕ)
    (hA : 0 < A) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ico A B, (n : ℝ) ^ q) -
      (-(A : ℝ) ^ (q + 1) / (q + 1) - -(B : ℝ) ^ (q + 1) / (q + 1))| ≤
      (A : ℝ) ^ q := by
  have hB : 0 < B := hA.trans_le hAB
  have htailA := rpowTail_error hq A hA
  have htailB := rpowTail_error hq B hB
  have hqnonpos : q ≤ 0 := by
    linarith
  have hterm : (B : ℝ) ^ q ≤ (A : ℝ) ^ q :=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hA) (Nat.cast_le.mpr hAB) hqnonpos
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ q) := Real.summable_nat_rpow.mpr hq
  have hdecompose : (∑ n ∈ Finset.Ico A B, (n : ℝ) ^ q) +
      (∑' n : ℕ, ((n + B : ℕ) : ℝ) ^ q) =
      ∑' n : ℕ, ((n + A : ℕ) : ℝ) ^ q := by
    rw [Finset.sum_Ico_eq_sub _ hAB]
    linarith [hsum.sum_add_tsum_nat_add A, hsum.sum_add_tsum_nat_add B]
  apply abs_le.mpr
  constructor
  · linarith [htailA.1, htailB.2]
  · linarith [htailA.2, htailB.1]

/-- For every positive natural `N`, the sum of `n ^ (-4 / 3)`
over `[N ^ 3, (N + 1) ^ 3)` differs from `3 / (N * (N + 1))` by at most
`N ^ (-4)`, uniformly for `N ≥ 1`. -/
theorem quarticCubicBlock_abs_error (N : ℕ) (hN : 0 < N) :
    |(∑ n ∈ Finset.Ico (N ^ 3) ((N + 1) ^ 3), (n : ℝ) ^ (-4 / 3 : ℝ)) -
      3 / ((N : ℝ) * (N + 1))| ≤ (N : ℝ) ^ (-4 : ℤ) := by
  have hq : (-4 / 3 : ℝ) < -1 := by
    norm_num
  have hAB : N ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ N) 3
  have herror := rpowSegment_abs_error hq (N ^ 3) ((N + 1) ^ 3) (pow_pos hN 3) hAB
  have hexponent : (-4 / 3 : ℝ) + 1 = -(1 : ℝ) / 3 := by
    norm_num
  have hprimitive : -((N ^ 3 : ℕ) : ℝ) ^ ((-4 / 3 : ℝ) + 1) / ((-4 / 3 : ℝ) + 1) -
      -(((N + 1) ^ 3 : ℕ) : ℝ) ^ ((-4 / 3 : ℝ) + 1) / ((-4 / 3 : ℝ) + 1) =
      3 / ((N : ℝ) * (N + 1)) := by
    rw [hexponent, cubic_rpow_neg_third N, cubic_rpow_neg_third (N + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    have hNreal : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hnext : (N : ℝ) + 1 ≠ 0 := by
      positivity
    field_simp
    ring
  have hterm : ((N ^ 3 : ℕ) : ℝ) ^ (-4 / 3 : ℝ) = (N : ℝ) ^ (-4 : ℤ) :=
    cubic_rpow_neg_nat N 4
  rwa [hprimitive, hterm] at herror

/-- The tail of the real `p`-series with exponent `s > 1` is asymptotic to
`(s - 1)⁻¹ * j ^ (1 - s)`. -/
theorem tsum_nat_add_rpow_isEquivalent {s : ℝ} (hs : 1 < s) :
    (fun j : ℕ ↦ ∑' k : ℕ, (j + k : ℝ) ^ (-s)) ~[atTop]
      (fun j : ℕ ↦ (s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) := by
  have hsummableExponent : -s < -1 := by
    linarith
  have hnegativeExponent : -s ≤ 0 := by
    linarith
  have hshiftedExponent : -s + 1 = -(s - 1) := by
    ring_nf
  have herrorExponent : -s - (1 - s) = -1 := by
    ring_nf
  have hsummable : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr hsummableExponent
  have hIntegral (j : ℕ) (hj : 0 < j) :
      ∫ x : ℝ in Set.Ioi (j : ℝ), x ^ (-s) =
        (s - 1)⁻¹ * (j : ℝ) ^ (1 - s) := by
    rw [integral_Ioi_rpow_of_lt hsummableExponent (Nat.cast_pos.mpr hj)]
    rw [hshiftedExponent, neg_div_neg_eq]
    ring_nf
  have hAntitone (j : ℕ) (hj : 0 < j) :
      AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Set.Ici (j : ℝ)) := by
    refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hnegativeExponent).mono ?_
    intro x hx
    exact (Nat.cast_pos.mpr hj).trans_le (Set.mem_Ici.mp hx)
  have hLower : ∀ᶠ j : ℕ in atTop,
      (s - 1)⁻¹ * (j : ℝ) ^ (1 - s) ≤ ∑' k : ℕ, (j + k : ℝ) ^ (-s) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [← hIntegral j hj]
    simpa only [Nat.cast_add, Nat.add_comm] using
      (hAntitone j hj).integral_le_tsum_comp_add j hsummable
        (fun x hx ↦ Real.rpow_nonneg (le_of_lt ((Nat.cast_pos.mpr hj).trans hx)) _)
  have hUpper : ∀ᶠ j : ℕ in atTop,
      (∑' k : ℕ, (j + k : ℝ) ^ (-s)) ≤
        (j : ℝ) ^ (-s) + (s - 1)⁻¹ * (j : ℝ) ^ (1 - s) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hshift : Summable (fun k : ℕ ↦ (j + k : ℝ) ^ (-s)) := by
      simpa only [Nat.cast_add, Nat.add_comm] using (summable_nat_add_iff j).mpr hsummable
    have htail := (hAntitone j hj).tsum_comp_add_le_integral j
      (integrableOn_Ioi_rpow_of_lt hsummableExponent (Nat.cast_pos.mpr hj))
      (fun x hx ↦ Real.rpow_nonneg (le_of_lt ((Nat.cast_pos.mpr hj).trans hx)) _)
    have htail' : (∑' k : ℕ, (k + j + 1 : ℝ) ^ (-s)) ≤
        ∫ x : ℝ in Set.Ioi (j : ℝ), x ^ (-s) := by
      simpa only [Nat.cast_add, Nat.cast_one] using htail
    calc
      (∑' k : ℕ, (j + k : ℝ) ^ (-s)) =
          (j : ℝ) ^ (-s) + ∑' k : ℕ, (k + j + 1 : ℝ) ^ (-s) := by
            simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_zero, Nat.zero_add,
              add_zero, zero_add, add_assoc, add_comm, add_left_comm] using hshift.tsum_eq_zero_add
      _ ≤ (j : ℝ) ^ (-s) + ∫ x : ℝ in Set.Ioi (j : ℝ), x ^ (-s) :=
        add_le_add_right htail' _
      _ = (j : ℝ) ^ (-s) + (s - 1)⁻¹ * (j : ℝ) ^ (1 - s) := by
        rw [hIntegral j hj]
  have hdenPos : ∀ᶠ j : ℕ in atTop,
      0 < (s - 1)⁻¹ * (j : ℝ) ^ (1 - s) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hdenPos.mono fun _ hj ↦ hj.ne')]
  have hErrorEq : ∀ᶠ j : ℕ in atTop,
      (j : ℝ) ^ (-s) / ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) =
        (s - 1) * (j : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    calc
      (j : ℝ) ^ (-s) / ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) =
          (s - 1) * ((j : ℝ) ^ (-s) / (j : ℝ) ^ (1 - s)) := by
            field_simp [ne_of_gt (sub_pos.mpr hs),
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _).ne']
      _ = (s - 1) * (j : ℝ) ^ (-s - (1 - s)) := by
        exact congrArg ((s - 1) * ·) (Real.rpow_sub (Nat.cast_pos.mpr hj) _ _).symm
      _ = (s - 1) * (j : ℝ)⁻¹ := by
        rw [herrorExponent, Real.rpow_neg_one]
  have hErrorTendsto : Tendsto
      (fun j : ℕ ↦ (j : ℝ) ^ (-s) / ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)))
      atTop (nhds 0) := by
    apply Tendsto.congr' (hErrorEq.mono fun _ hj ↦ hj.symm)
    have hconst : Tendsto (fun _ : ℕ ↦ s - 1) atTop (nhds (s - 1)) :=
      tendsto_const_nhds
    simpa only [Function.comp_apply, mul_zero] using hconst.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hUpperTendsto : Tendsto
      (fun j : ℕ ↦ 1 + (j : ℝ) ^ (-s) / ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)))
      atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hErrorTendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hUpperTendsto ?_ ?_
  · filter_upwards [hLower, hdenPos] with j hj hpos
    exact (one_le_div hpos).mpr hj
  · filter_upwards [hUpper, hdenPos] with j hj hpos
    calc
      (∑' k : ℕ, (j + k : ℝ) ^ (-s)) /
          ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) ≤
          ((j : ℝ) ^ (-s) + (s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) /
            ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) :=
        (div_le_div_iff_of_pos_right hpos).mpr hj
      _ = 1 + (j : ℝ) ^ (-s) /
          ((s - 1)⁻¹ * (j : ℝ) ^ (1 - s)) := by
        rw [add_div, div_self hpos.ne']
        ring_nf

section

open Finset

/-- Each summand of the inverse-square series starting at `k + 1` is nonnegative. -/
private lemma shifted_inv_sq_nonneg (k n : ℕ) :
    0 ≤ (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
  positivity

/-- The first `n` inverse-square terms starting at `k + 1` sum to the inverse-square
sum over the open interval `(k, k + n + 1)` in `ℕ`. -/
private lemma sum_range_shifted_inv_sq_eq_sum_Ioo_inv_sq (k n : ℕ) :
    (∑ i ∈ range n, (((i + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹) =
      ∑ i ∈ Ioo k (k + n + 1), (((i : ℝ) ^ 2)⁻¹) := by
  -- Rewrite the shifted range as an interval translated by `k + 1`.
  rw [Finset.range_eq_Ico]
  rw [Finset.sum_Ico_add' (fun i : ℕ ↦ (((i : ℝ) ^ 2)⁻¹)) 0 n (k + 1)]
  rw [Nat.zero_add, Nat.add_assoc]
  -- The translated interval is exactly `Ioo k (k + n + 1)`.
  congr 1
  ext i
  simp only [mem_Ico, mem_Ioo]
  omega

/-- The inverse-square series starting at `k + 1` is bounded by
`2 / (k + 1)`. -/
private lemma tsum_shifted_inv_sq_le_two_div (k : ℕ) :
    (∑' n : ℕ, (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
  -- Compare every partial sum with the standard interval estimate from mathlib.
  refine Real.tsum_le_of_sum_range_le (shifted_inv_sq_nonneg k) ?_
  intro n
  calc
    ∑ i ∈ range n, (((i + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹
      = ∑ i ∈ Ioo k (k + n + 1), (((i : ℝ) ^ 2)⁻¹) :=
        sum_range_shifted_inv_sq_eq_sum_Ioo_inv_sq k n
    _ ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
      simpa using (sum_Ioo_inv_sq_le k (k + n + 1) : _)

/-- For real `x`, the inverse-square series starting at `⌊x⌋₊ + 1`,
multiplied by `2 * x`, is at most `4`. -/
private lemma two_mul_tsum_nat_add_floor_add_one_inv_sq_le_four (x : ℝ) :
    2 * x * (∑' n : ℕ, (((n + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹) ≤ 4 := by
  let k : ℕ := ⌊x⌋₊
  let tail : ℝ := ∑' n : ℕ, (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹
  -- First apply the canonical tail estimate with the shifted starting index.
  have htail : tail ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
    simpa [tail] using tsum_shifted_inv_sq_le_two_div k
  have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by
    positivity
  -- The floor inequality gives `x ≤ k + 1`.
  have hxk : x ≤ ((k + 1 : ℕ) : ℝ) := by
    exact (Nat.lt_succ_floor x).le
  have htail_nonneg : 0 ≤ tail := by
    exact tsum_nonneg (shifted_inv_sq_nonneg k)
  have hmul : tail * ((k + 1 : ℕ) : ℝ) ≤ 2 := by
    exact (le_div_iff₀ hk_pos).mp htail
  -- Monotonicity transfers the bound from `k + 1` down to `x`.
  have hxtail : x * tail ≤ 2 := by
    calc
      x * tail ≤ ((k + 1 : ℕ) : ℝ) * tail := by gcongr
      _ = tail * ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ 2 := hmul
  have htwo : 2 * x * tail ≤ 4 := by
    nlinarith
  simpa [k, tail, mul_assoc, mul_left_comm, mul_comm] using htwo

/-- For nonnegative real `x`, the inverse-square sum over naturals strictly above `x`
is the shifted series starting at `⌊x⌋₊ + 1`. -/
private lemma nat_tail_subtype_tsum_eq_shifted_floor_tail {x : ℝ} (hx : 0 ≤ x) :
    (∑' n : {n : ℕ // x < (n : ℝ)}, ((n : ℝ) ^ 2)⁻¹) =
      ∑' n : ℕ, (((n + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
  let k : ℕ := ⌊x⌋₊
  have hset :
      {n : ℕ | x < (n : ℝ)} = {n : ℕ | n ∉ range (k + 1)} := by
    ext n
    change x < (n : ℝ) ↔ n ∉ range (k + 1)
    rw [Finset.mem_range, Nat.not_lt, Nat.succ_le_iff]
    exact (Nat.floor_lt hx).symm
  let e : {n : ℕ // x < (n : ℝ)} ≃ {n : ℕ // n ∉ range (k + 1)} :=
    Equiv.subtypeEquivProp hset
  -- First replace the tail condition by the complement of `range (k + 1)`.
  calc
    (∑' n : {n : ℕ // x < (n : ℝ)}, ((n : ℝ) ^ 2)⁻¹) =
        ∑' n : {n : ℕ // n ∉ range (k + 1)}, ((n : ℝ) ^ 2)⁻¹ := by
          have he (n : {n : ℕ // x < (n : ℝ)}) : (e n : ℕ) = (n : ℕ) := rfl
          simpa only [he] using
            e.tsum_eq (fun n : {n : ℕ // n ∉ range (k + 1)} ↦ ((n : ℝ) ^ 2)⁻¹)
    -- Then use `notMemRangeEquiv` to identify that complement with a shifted copy of `ℕ`.
    _ = ∑' n : ℕ, ((((notMemRangeEquiv (k + 1)).symm n : ℕ) : ℝ) ^ 2)⁻¹ := by
          simpa using
            ((notMemRangeEquiv (k + 1)).symm.tsum_eq
              (fun n : {n : ℕ // n ∉ range (k + 1)} ↦ ((n : ℝ) ^ 2)⁻¹)).symm
    -- Finally, `notMemRangeEquiv` shifts the index by exactly `k + 1`.
    _ = ∑' n : ℕ, (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
          simp

/-- For nonnegative real `x`, twice `x` times the inverse-square sum over natural
numbers strictly greater than `x` is at most `4`. -/
theorem two_mul_tsum_nat_tail_inv_sq_le_four {x : ℝ} (hx : 0 ≤ x) :
    2 * x * (∑' n : {n : ℕ // x < (n : ℝ)}, ((n : ℝ) ^ 2)⁻¹) ≤ 4 := by
  -- Rewrite the subtype-indexed tail as the shifted series starting at `⌊x⌋₊ + 1`.
  rw [nat_tail_subtype_tsum_eq_shifted_floor_tail hx]
  -- The remaining estimate is exactly the shifted-tail bound proved above.
  exact two_mul_tsum_nat_add_floor_add_one_inv_sq_le_four x

end

end Real

namespace Asymptotics.IsEquivalent

/-- If `ε j` is asymptotic to `C * j ^ (-1 / p)` for positive `C` and `p`,
then the sequence `ε j ^ q` is summable exactly when `p < q`. -/
theorem summable_rpow_iff {ε : ℕ → ℝ} {C p q : ℝ}
    (hε : ε ~[atTop] (fun j ↦ C * (j : ℝ) ^ (-1 / p))) (hC : 0 < C) (hp : 0 < p) :
    Summable (fun j ↦ ε j ^ q) ↔ p < q := by
  have hpow := Asymptotics.IsEquivalent.rpow (r := q)
    (fun j ↦ mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _)) hε
  refine hpow.summable_iff_nat.trans ?_
  have hcomparison :
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-1 / p)) ^ q =
        (fun j : ℕ ↦ C ^ q * (j : ℝ) ^ (-q / p)) := by
    funext j
    rw [Pi.pow_apply, Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _),
      ← Real.rpow_mul (Nat.cast_nonneg j)]
    congr 2
    field_simp [hp.ne']
  rw [hcomparison, summable_mul_left_iff (Real.rpow_pos_of_pos hC q).ne',
    Real.summable_nat_rpow]
  constructor
  · intro h
    have h' := (div_lt_iff₀ hp).mp h
    linarith
  · intro h
    apply (div_lt_iff₀ hp).mpr
    linarith

/-- If `ε j` is asymptotic to `C * j ^ (-1 / p)` for positive `C` and `p`, then
for `p < q` its shifted `q`-power tail has sharp asymptotic coefficient
`C ^ q * (p / (q - p))`. -/
theorem tail_rpow_isEquivalent {ε : ℕ → ℝ} {C p q : ℝ}
    (hε : ε ~[atTop] (fun j ↦ C * (j : ℝ) ^ (-1 / p))) (hC : 0 < C)
    (hp : 0 < p) (hq : p < q) :
    (fun j : ℕ ↦ ∑' k : ℕ, ε (j + k) ^ q) ~[atTop]
      (fun j : ℕ ↦ C ^ q * (p / (q - p)) * (j : ℝ) ^ (1 - q / p)) := by
  have hpow := Asymptotics.IsEquivalent.rpow (r := q)
    (fun j ↦ mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _)) hε
  have hcomparison :
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-1 / p)) ^ q =
        (fun j : ℕ ↦ C ^ q * (j : ℝ) ^ (-q / p)) := by
    funext j
    rw [Pi.pow_apply, Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _),
      ← Real.rpow_mul (Nat.cast_nonneg j)]
    congr 2
    field_simp [hp.ne']
  rw [hcomparison] at hpow
  have hexponent : -q / p < -1 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  have hcomparisonSummable : Summable (fun j : ℕ ↦ C ^ q * (j : ℝ) ^ (-q / p)) :=
    (Real.summable_nat_rpow.mpr hexponent).mul_left (C ^ q)
  have hcomparisonPos : ∀ᶠ j : ℕ in atTop, 0 < C ^ q * (j : ℝ) ^ (-q / p) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact mul_pos (Real.rpow_pos_of_pos hC q) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _)
  -- First pass the asymptotic equivalence through shifted summation.
  have htail := tsum_nat_add hpow hcomparisonSummable hcomparisonPos
  have hratio : 1 < q / p := by
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hbase := Real.tsum_nat_add_rpow_isEquivalent hratio
  have hscaled := (IsEquivalent.refl : (fun _ : ℕ ↦ C ^ q) ~[atTop] fun _ ↦ C ^ q).mul hbase
  have htailComparison : ∀ j : ℕ,
      (∑' k : ℕ, C ^ q * ((j + k : ℕ) : ℝ) ^ (-q / p)) =
        C ^ q * ∑' k : ℕ, (j + k : ℝ) ^ (-(q / p)) := by
    intro j
    have hshift : Summable (fun k : ℕ ↦ (j + k : ℝ) ^ (-q / p)) := by
      simpa only [Nat.cast_add, Nat.add_comm] using
        (summable_nat_add_iff j).mpr (Real.summable_nat_rpow.mpr hexponent)
    simpa only [Nat.cast_add, neg_div] using hshift.tsum_mul_left (C ^ q)
  have hcoefficient : (q / p - 1)⁻¹ = p / (q - p) := by
    field_simp [hp.ne', sub_ne_zero.mpr hq.ne]
  have hscaled' :
      (fun j : ℕ ↦ ∑' k : ℕ, C ^ q * ((j + k : ℕ) : ℝ) ^ (-q / p)) ~[atTop]
        (fun j : ℕ ↦ C ^ q * (p / (q - p)) * (j : ℝ) ^ (1 - q / p)) := by
    refine hscaled.congr_left (Eventually.of_forall fun j ↦ ?_) |>.congr_right
      (Eventually.of_forall fun j ↦ ?_)
    · simpa only [Pi.mul_apply] using (htailComparison j).symm
    · simp only [Pi.mul_apply]
      rw [hcoefficient]
      ring_nf
  simpa only [Pi.pow_apply] using htail.trans hscaled'

/-- If `ε j` is asymptotic to `C * j ^ (-1 / p)` for positive `C` and `p`, then
for `p < q` its shifted `q`-power tail is asymptotic to
`C ^ p * (p / (q - p)) * ε j ^ (q - p)`. -/
theorem tail_rpow_isEquivalent_self {ε : ℕ → ℝ} {C p q : ℝ}
    (hε : ε ~[atTop] (fun j ↦ C * (j : ℝ) ^ (-1 / p))) (hC : 0 < C)
    (hp : 0 < p) (hq : p < q) :
    (fun j : ℕ ↦ ∑' k : ℕ, ε (j + k) ^ q) ~[atTop]
      (fun j : ℕ ↦ C ^ p * (p / (q - p)) * ε j ^ (q - p)) := by
  have hpow := Asymptotics.IsEquivalent.rpow (r := q - p)
    (fun j ↦ mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _)) hε
  have hcomparison :
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-1 / p)) ^ (q - p) =
        (fun j : ℕ ↦ C ^ (q - p) * (j : ℝ) ^ (1 - q / p)) := by
    funext j
    rw [Pi.pow_apply, Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _),
      ← Real.rpow_mul (Nat.cast_nonneg j)]
    congr 2
    field_simp [hp.ne']
    ring_nf
  rw [hcomparison] at hpow
  have htail := tail_rpow_isEquivalent hε hC hp hq
  have hscaled :
      (fun j : ℕ ↦ C ^ p * (p / (q - p)) * ε j ^ (q - p)) ~[atTop]
        (fun j : ℕ ↦ C ^ p * (p / (q - p)) *
          (C ^ (q - p) * (j : ℝ) ^ (1 - q / p))) := by
    have hconst :
        (fun _ : ℕ ↦ C ^ p * (p / (q - p))) ~[atTop]
          (fun _ : ℕ ↦ C ^ p * (p / (q - p))) := IsEquivalent.refl
    have hmul := hconst.mul hpow
    convert hmul using 1 <;> (try funext j) <;>
      simp only [Pi.mul_apply, Pi.pow_apply]
  have hcoeff : ∀ j : ℕ,
      C ^ q * (p / (q - p)) * (j : ℝ) ^ (1 - q / p) =
        C ^ p * (p / (q - p)) *
          (C ^ (q - p) * (j : ℝ) ^ (1 - q / p)) := by
    intro j
    have hCpow : C ^ q = C ^ p * C ^ (q - p) := by
      calc
        C ^ q = C ^ (p + (q - p)) := by
          congr 1
          ring
        _ = C ^ p * C ^ (q - p) := Real.rpow_add hC _ _
    rw [hCpow]
    ring
  have htail' := htail.congr_right (Eventually.of_forall hcoeff)
  exact htail'.trans hscaled.symm

/-- Under the same power-scale asymptotic hypotheses, the shifted `q`-power tail is
`O(j ^ (1 - q / p))` whenever `p < q`. -/
theorem tail_rpow_isBigO {ε : ℕ → ℝ} {C p q : ℝ}
    (hε : ε ~[atTop] (fun j ↦ C * (j : ℝ) ^ (-1 / p))) (hC : 0 < C)
    (hp : 0 < p) (hq : p < q) :
    (fun j : ℕ ↦ ∑' k : ℕ, ε (j + k) ^ q) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ) ^ (1 - q / p)) := by
  exact (tail_rpow_isEquivalent hε hC hp hq).isBigO.trans
    (isBigO_const_mul_self (C ^ q * (p / (q - p)))
      (fun j : ℕ ↦ (j : ℝ) ^ (1 - q / p)) atTop)

/-- Under the same power-scale asymptotic hypotheses, the shifted `q`-power tail is
`O(ε j ^ (q - p))` whenever `p < q`. -/
theorem tail_rpow_isBigO_self {ε : ℕ → ℝ} {C p q : ℝ}
    (hε : ε ~[atTop] (fun j ↦ C * (j : ℝ) ^ (-1 / p))) (hC : 0 < C)
    (hp : 0 < p) (hq : p < q) :
    (fun j : ℕ ↦ ∑' k : ℕ, ε (j + k) ^ q) =O[atTop]
      (fun j : ℕ ↦ ε j ^ (q - p)) := by
  have hpow := Asymptotics.IsEquivalent.rpow (r := q - p)
    (fun j ↦ mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _)) hε
  have hcomparison :
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-1 / p)) ^ (q - p) =
        (fun j : ℕ ↦ C ^ (q - p) * (j : ℝ) ^ (1 - q / p)) := by
    funext j
    rw [Pi.pow_apply, Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _),
      ← Real.rpow_mul (Nat.cast_nonneg j)]
    congr 2
    field_simp [hp.ne']
    ring_nf
  rw [hcomparison] at hpow
  have hindex : (fun j : ℕ ↦ (j : ℝ) ^ (1 - q / p)) =O[atTop]
      (fun j : ℕ ↦ ε j ^ (q - p)) := by
    have hconstant : C ^ (q - p) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
    exact (isBigO_self_const_mul hconstant
      (fun j : ℕ ↦ (j : ℝ) ^ (1 - q / p)) atTop).trans hpow.isBigO_symm
  exact (tail_rpow_isBigO hε hC hp hq).trans hindex

end Asymptotics.IsEquivalent

end

public section

open Set Filter Real
open scoped BigOperators

/-- Telescoping sum for successive differences. -/
private lemma Real.sum_range_sub_telescope (u : ℕ → ℝ) :
    ∀ N, (Finset.sum (Finset.range N) fun n => u n - u (n + 1)) = u 0 - u N := by
  intro N
  induction N with
  | zero =>
      simp
  | succ N ih =>
      calc
        Finset.sum (Finset.range N.succ) (fun n => u n - u (n + 1))
            = Finset.sum (Finset.range N) (fun n => u n - u (n + 1)) +
                (u N - u (N + 1)) := by
              simpa using
                (Finset.sum_range_succ (f := fun n => u n - u (n + 1)) N)
        _ = (u 0 - u N) + (u N - u (N + 1)) := by simp [ih]
        _ = u 0 - u (N + 1) := by ring

/-- For `m ≥ 1`, the term `1 / m^2` dominates the telescoping difference
`1 / m - 1 / (m + 1)`. -/
private lemma Real.inv_sq_ge_sub_inv_succ {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≥ 1 / (m : ℝ) - 1 / (m.succ : ℝ) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have hdiff :
      1 / (m : ℝ) - 1 / (m.succ : ℝ) =
        1 / ((m : ℝ) * (m.succ : ℝ)) := by
    have hmsucc : (m.succ : ℝ) = (m : ℝ) + 1 := by norm_cast
    have hcalc :
        1 / (m : ℝ) - 1 / ((m : ℝ) + 1) =
          1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      have hpos : (m : ℝ) + 1 ≠ 0 := by nlinarith
      field_simp [hm0', hpos]
      ring_nf
    simpa [hmsucc] using hcalc
  have hmul_le : (m : ℝ) ^ 2 ≤ (m : ℝ) * (m.succ : ℝ) := by
    have hm_nonneg : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have hm_le : (m : ℝ) ≤ m.succ := by exact_mod_cast (Nat.le_succ m)
    nlinarith
  have hpos : 0 < (m : ℝ) ^ 2 := pow_pos hm0 _
  have hrecip :
      1 / ((m : ℝ) * (m.succ : ℝ)) ≤ 1 / (m : ℝ) ^ 2 :=
    one_div_le_one_div_of_le hpos hmul_le
  calc
    1 / (m : ℝ) - 1 / (m.succ : ℝ)
        = 1 / ((m : ℝ) * (m.succ : ℝ)) := hdiff
    _ ≤ 1 / (m : ℝ) ^ 2 := hrecip

/-- For `m ≥ 1`, the next term `1 / (m + 1)^2` is bounded above by the same
telescoping difference `1 / m - 1 / (m + 1)`. -/
private lemma Real.inv_sq_succ_le_sub_inv {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m.succ : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / (m.succ : ℝ) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have hmpos_succ : 0 < (m.succ : ℝ) := by exact_mod_cast (Nat.succ_pos m)
  have hdiff :
      1 / (m : ℝ) - 1 / (m.succ : ℝ) =
        1 / ((m : ℝ) * (m.succ : ℝ)) := by
    have hmsucc : (m.succ : ℝ) = (m : ℝ) + 1 := by norm_cast
    have hcalc :
        1 / (m : ℝ) - 1 / ((m : ℝ) + 1) =
          1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      have hpos : (m : ℝ) + 1 ≠ 0 := by nlinarith
      field_simp [hm0', hpos]
      ring_nf
    simpa [hmsucc] using hcalc
  have hmul_le : (m : ℝ) * (m.succ : ℝ) ≤ (m.succ : ℝ) ^ 2 := by
    have hm_nonneg : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have hm_le : (m : ℝ) ≤ m.succ := by exact_mod_cast (Nat.le_succ m)
    nlinarith
  have hpos : 0 < (m : ℝ) * (m.succ : ℝ) := by
    nlinarith [hm0, hmpos_succ]
  have hrecip :
      1 / (m.succ : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * (m.succ : ℝ)) :=
    one_div_le_one_div_of_le hpos hmul_le
  calc
    (1 : ℝ) / (m.succ : ℝ) ^ 2
        ≤ 1 / ((m : ℝ) * (m.succ : ℝ)) := hrecip
    _ = 1 / (m : ℝ) - 1 / (m.succ : ℝ) := hdiff.symm

/-- For a positive natural number `k`, the reciprocal-square series starting at `k` lies between `1 / k` and `1 / k + 1 / k²`. -/
lemma Real.one_div_nat_sq_tail_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) ∧
      tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) ≤
        1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := by
  have h := Real.rpowTail_error (q := (-2 : ℝ)) (by norm_num) k (Nat.succ_le_iff.mp hk)
  have hpow (x : ℝ) : x ^ (-2 : ℝ) = 1 / x ^ (2 : ℕ) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
    simp [one_div, inv_pow]
  have h' :
      0 ≤ (∑' n : ℕ, (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) - 1 / (k : ℝ) ∧
      (∑' n : ℕ, (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) - 1 / (k : ℝ) ≤
        1 / (k : ℝ) ^ 2 := by
    norm_num [hpow, Real.rpow_neg_one] at h ⊢
    exact h
  constructor <;> linarith [h'.1, h'.2]

/-- Using the integral test with `f x = 1 / x^2` gives explicit
bounds on the Basel series. For any integer `k ≥ 1`,
`∑_{n=1}^{k-1} 1 / n^2 + 1 / k ≤ ∑_{n=1}^{∞} 1 / n^2 ≤
∑_{n=1}^{k-1} 1 / n^2 + 1 / k + 1 / k^2`. Numerically, taking `k = 10`
shows the sum lies between `1.6397…` and `1.6497…`, while the exact value is
`π^2 / 6 ≈ 1.6449…`. -/
theorem Real.one_div_nat_sq_bounds {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ∧
      ((Finset.sum (Finset.range (k - 1))
            (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) + 1 / (k : ℝ) ≤
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2)) ∧
      (tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ≤
        Finset.sum (Finset.range (k - 1))
    (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) + 1 / (k : ℝ) +
          1 / ((k : ℝ) ^ 2))) :=
by
  classical
  -- Basic summability of the p-series with `p = 2`.
  have hbase :
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
    (Real.summable_one_div_nat_pow).2 (by decide)
  have hs :
      Summable (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hbase
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  -- Splitting the full sum into the first `k - 1` terms and the tail.
  have hsplit :
      Finset.sum (Finset.range (k - 1))
            (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
          tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) =
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) := by
    simpa [hk', Nat.succ_eq_add_one, Nat.add_assoc] using
      (Summable.sum_add_tsum_nat_add (k := k - 1) hs)
  have htsum_comm :
      tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) +
        Finset.sum (Finset.range (k - 1))
          (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) =
      tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) := by
    calc
      tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) +
            Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2)
          =
          Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
            tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) := by
        ac_rfl
      _ = tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) := hsplit
  have htail := Real.one_div_nat_sq_tail_bounds hk
  -- Assemble the bounds.
  constructor
  · exact hs
  constructor
  · -- Lower bound with the partial sum.
    have hineq :=
      add_le_add_left htail.1
        (Finset.sum (Finset.range (k - 1))
          (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2))
    have hsum_le :
        Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) + 1 / (k : ℝ) ≤
          tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) := by
      have hrewrite := hsplit
      linarith
    exact hsum_le
  · -- Upper bound with the partial sum.
    have htsum :
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) =
          Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
            tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) := by
      exact hsplit.symm
    have hbound :
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ≤
          Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
            (1 / (k : ℝ) ^ 2 + 1 / (k : ℝ)) := by
      calc
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2)
            = Finset.sum (Finset.range (k - 1))
                  (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
                tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) := htsum
        _ ≤ Finset.sum (Finset.range (k - 1))
                (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
              (1 / (k : ℝ) ^ 2 + 1 / (k : ℝ)) := by
              linarith [htail.2]
    calc
      tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ≤
          Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
            (1 / (k : ℝ) ^ 2 + 1 / (k : ℝ)) := hbound
      _ =
          Finset.sum (Finset.range (k - 1))
              (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) +
            1 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
        ac_rfl

end
