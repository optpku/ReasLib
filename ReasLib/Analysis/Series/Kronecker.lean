/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker's lemma

Let `b` be a nondecreasing sequence of nonnegative weights tending to
infinity. If the partial sums of a real sequence `y` converge, then the
weighted partial sums `∑ i < n, b i * y i` divided by `b n` tend to zero.
The proof uses summation by parts to express the weighted sum in terms of
the tails of the convergent series and the successive increments of `b`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NNReal

/-- Discrete summation by parts for a weighted finite difference sum. -/
private lemma weightedSumByParts_eq
    (b u : ℕ → ℝ) :
    ∀ n,
      ∑ i ∈ Finset.range n, b i * (u i - u (i + 1)) =
        b 0 * u 0 + ∑ i ∈ Finset.Icc 1 (n - 1), (b i - b (i - 1)) * u i - b (n - 1) * u n
  | 0 => by
      -- Proof comment: the empty weighted sum matches the degenerate boundary expression.
      simp
  | n + 1 => by
      -- Proof comment: split off the final term and reinsert it into the boundary sum.
      calc
        ∑ i ∈ Finset.range (n + 1), b i * (u i - u (i + 1))
          = (∑ i ∈ Finset.range n, b i * (u i - u (i + 1))) + b n * (u n - u (n + 1)) := by
              rw [Finset.sum_range_succ]
        _ = b 0 * u 0 + ∑ i ∈ Finset.Icc 1 (n - 1), (b i - b (i - 1)) * u i
              - b (n - 1) * u n + b n * (u n - u (n + 1)) := by
              rw [weightedSumByParts_eq b u n]
        _ = b 0 * u 0 + ∑ i ∈ Finset.Icc 1 n, (b i - b (i - 1)) * u i - b n * u (n + 1) := by
              by_cases hn : n = 0
              · subst hn
                ring
              · have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
                  ext i
                  simp [Finset.mem_insert, Finset.mem_Icc]
                  omega
                rw [hsplit, Finset.sum_insert]
                · ring
                · simp [Nat.pos_iff_ne_zero.mpr hn]

/-- Adjacent differences telescope across a finite interval. -/
private lemma sum_Icc_adjacent_sub
    (b : ℕ → ℝ) (K m : ℕ) :
    ∑ i ∈ Finset.Icc (K + 1) (K + m), (b i - b (i - 1)) = b (K + m) - b K := by
  induction m with
  | zero =>
      -- Proof comment: the interval is empty, so the telescoping sum vanishes.
      simp
  | succ m ih =>
      -- Proof comment: append the top endpoint and collapse the new adjacent difference.
      rw [show K + (m + 1) = K + m + 1 by omega]
      rw [Finset.sum_Icc_succ_top (show K + 1 ≤ K + m + 1 by omega), ih]
      have hpred : K + m + 1 - 1 = K + m := by omega
      rw [hpred]
      ring

/-- For monotone nonnegative weights tending to infinity, convergence of the partial sums of
`y` implies that the weighted partial sums divided by the current weight tend to zero. -/
theorem tendsto_weighted_sum_div
    (b : ℕ → NNReal) (hb_mono : Monotone b) (hb_tendsto : Tendsto b atTop atTop)
    (y : ℕ → ℝ) {l : ℝ}
    (hy_tendsto : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, y i) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ ((b n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, (b i : ℝ) * y i) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, y i
  let u : ℕ → ℝ := fun n ↦ l - s n
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    -- Proof comment: the remainder sequence is exactly the limit minus the convergent partial sum.
    have hconst : Tendsto (fun _ : ℕ ↦ l) atTop (𝓝 l) := tendsto_const_nhds
    simpa [u, s] using hconst.sub hy_tendsto
  have hb_real_tendsto : Tendsto (fun n : ℕ ↦ (b n : ℝ)) atTop atTop := by
    -- Proof comment: pass from the `NNReal` weights to their real-valued coercions once.
    exact (NNReal.tendsto_coe_atTop).2 hb_tendsto
  have hy_eq : ∀ i, y i = u i - u (i + 1) := by
    intro i
    -- Proof comment: the remainder differences recover the original summands by telescoping the
    -- partial sums.
    dsimp [u, s]
    rw [Finset.sum_range_succ]
    ring
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 hu_tendsto) (ε / 4) (by positivity)
  let K : ℕ := max K0 1
  let head : ℝ :=
    (b 0 : ℝ) * u 0 + ∑ i ∈ Finset.Icc 1 K, ((b i : ℝ) - b (i - 1)) * u i
  have hlarge_event : ∀ᶠ n in atTop, max 1 (4 * |head| / ε) ≤ (b n : ℝ) :=
    (tendsto_atTop.1 hb_real_tendsto) (max 1 (4 * |head| / ε))
  rcases Filter.mem_atTop_sets.1 hlarge_event with ⟨N0, hN0⟩
  refine ⟨max (K + 1) N0, fun n hn ↦ ?_⟩
  have hnK : K + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hb_large : max 1 (4 * |head| / ε) ≤ (b n : ℝ) := hN0 n hnN0
  have hb_pos : 0 < (b n : ℝ) := by
    have h_one : (1 : ℝ) ≤ (b n : ℝ) := le_trans (le_max_left _ _) hb_large
    linarith
  have hu_small : ∀ i ≥ K, |u i| < ε / 4 := by
    intro i hi
    simpa [Real.dist_eq] using hK0 i (le_trans (le_max_left _ _) hi)
  have hsplit :
      ∑ i ∈ Finset.Icc 1 (n - 1), ((b i : ℝ) - b (i - 1)) * u i =
        ∑ i ∈ Finset.Icc 1 K, ((b i : ℝ) - b (i - 1)) * u i +
          ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i := by
    have hEq :
        Finset.Icc 1 (n - 1) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (n - 1) := by
      ext i
      simp [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hEq, Finset.sum_union]
    · refine Finset.disjoint_left.2 ?_
      intro i hi1 hi2
      simp at hi1 hi2
      omega
  have hdecomp :
      ∑ i ∈ Finset.range n, (b i : ℝ) * y i =
        head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
          (b (n - 1) : ℝ) * u n := by
    -- Proof comment: the summation-by-parts identity isolates a fixed head, a small tail, and the
    -- final boundary remainder.
    have hsummand :
        ∑ i ∈ Finset.range n, (b i : ℝ) * y i =
          ∑ i ∈ Finset.range n, (b i : ℝ) * (u i - u (i + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hy_eq i]
    calc
      ∑ i ∈ Finset.range n, (b i : ℝ) * y i =
          ∑ i ∈ Finset.range n, (b i : ℝ) * (u i - u (i + 1)) := hsummand
      _ =
          (b 0 : ℝ) * u 0 +
            ∑ i ∈ Finset.Icc 1 (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
              (b (n - 1) : ℝ) * u n := by
            rw [weightedSumByParts_eq (fun k ↦ (b k : ℝ)) u n]
      _ = head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
            (b (n - 1) : ℝ) * u n := by
            rw [hsplit]
            dsimp [head]
            ring
  have hhead_div : |head| / (b n : ℝ) ≤ ε / 4 := by
    have hbound : 4 * |head| / ε ≤ (b n : ℝ) := le_trans (le_max_right _ _) hb_large
    have hmul : 4 * |head| ≤ ε * (b n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ hε).1 hbound
    exact (div_le_iff₀ hb_pos).2 <| by nlinarith
  have hcoeff_nonneg :
      ∀ i ∈ Finset.Icc (K + 1) (n - 1), 0 ≤ ((b i : ℝ) - b (i - 1)) := by
    intro i hi
    have hleNN : b (i - 1) ≤ b i := hb_mono (Nat.sub_le i 1)
    exact sub_nonneg.mpr (by exact_mod_cast hleNN)
  have htail_telescopes :
      ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) =
        (b (n - 1) : ℝ) - b K := by
    have haux := sum_Icc_adjacent_sub (fun k ↦ (b k : ℝ)) K (n - (K + 1))
    have htop : K + (n - (K + 1)) = n - 1 := by omega
    simpa [htop] using haux
  have htail_div :
      |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| / (b n : ℝ) ≤ ε / 4 := by
    have htail_abs :
        |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
          ((∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1))) * (ε / 4)) := by
      calc
        |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
            ∑ i ∈ Finset.Icc (K + 1) (n - 1), |((b i : ℝ) - b (i - 1)) * u i| := by
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc (K + 1) (n - 1), (((b i : ℝ) - b (i - 1)) * (ε / 4)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hi_geK : K ≤ i := le_trans (Nat.le_succ K) (Finset.mem_Icc.mp hi).1
              have hu_i : |u i| ≤ ε / 4 := le_of_lt (hu_small i hi_geK)
              rw [abs_mul, abs_of_nonneg (hcoeff_nonneg i hi)]
              exact mul_le_mul_of_nonneg_left hu_i (hcoeff_nonneg i hi)
        _ = (∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1))) * (ε / 4) := by
              simpa using
                (Finset.sum_mul (Finset.Icc (K + 1) (n - 1))
                  (fun i ↦ ((b i : ℝ) - b (i - 1))) (ε / 4)).symm
    have hpred_le : (b (n - 1) : ℝ) ≤ (b n : ℝ) := by
      exact_mod_cast hb_mono (Nat.sub_le n 1)
    have hK_nonneg : 0 ≤ (b K : ℝ) := by positivity
    have htail_mul :
        |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
          (ε / 4) * (b n : ℝ) := by
      calc
        |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
            ((∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1))) * (ε / 4)) := htail_abs
        _ = (((b (n - 1) : ℝ) - b K) * (ε / 4)) := by rw [htail_telescopes]
        _ ≤ (ε / 4) * (b n : ℝ) := by
            have hdiff_le : ((b (n - 1) : ℝ) - b K) ≤ (b n : ℝ) := by
              nlinarith
            nlinarith
    exact (div_le_iff₀ hb_pos).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using htail_mul
  have hboundary_div : |(b (n - 1) : ℝ) * u n| / (b n : ℝ) ≤ ε / 4 := by
    have hpred_le : (b (n - 1) : ℝ) ≤ (b n : ℝ) := by
      exact_mod_cast hb_mono (Nat.sub_le n 1)
    have hu_n : |u n| ≤ ε / 4 := le_of_lt (hu_small n (by omega))
    have hmul :
        |(b (n - 1) : ℝ) * u n| ≤ (ε / 4) * (b n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        (b (n - 1) : ℝ) * |u n| ≤ (b n : ℝ) * (ε / 4) :=
          mul_le_mul hpred_le hu_n (abs_nonneg _) (by positivity)
        _ = (ε / 4) * (b n : ℝ) := mul_comm _ _
    exact (div_le_iff₀ hb_pos).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have htriangle :
      |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
          (b (n - 1) : ℝ) * u n| ≤
        |head| +
          |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| +
            |(b (n - 1) : ℝ) * u n| := by
    have h1 :
        |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
            (b (n - 1) : ℝ) * u n| ≤
          |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| +
            |(b (n - 1) : ℝ) * u n| := by
      simpa [sub_eq_add_neg, abs_neg] using
        abs_add_le
          (head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i)
          (-(b (n - 1) : ℝ) * u n)
    have h2 :
        |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
          |head| +
            |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| := by
      exact abs_add_le _ _
    linarith
  have hnum_div :
      |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
          (b (n - 1) : ℝ) * u n| / (b n : ℝ) < ε := by
    have hhead_mul : |head| ≤ (ε / 4) * (b n : ℝ) := (div_le_iff₀ hb_pos).1 hhead_div
    have htail_mul :
        |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| ≤
          (ε / 4) * (b n : ℝ) := (div_le_iff₀ hb_pos).1 htail_div
    have hboundary_mul : |(b (n - 1) : ℝ) * u n| ≤ (ε / 4) * (b n : ℝ) :=
      (div_le_iff₀ hb_pos).1 hboundary_div
    have hle :
        |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
            (b (n - 1) : ℝ) * u n| / (b n : ℝ) ≤ 3 * ε / 4 := by
      apply (div_le_iff₀ hb_pos).2
      calc
        |head + ∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i -
            (b (n - 1) : ℝ) * u n| ≤
              |head| +
                |∑ i ∈ Finset.Icc (K + 1) (n - 1), ((b i : ℝ) - b (i - 1)) * u i| +
                  |(b (n - 1) : ℝ) * u n| := htriangle
        _ ≤ (ε / 4) * (b n : ℝ) + (ε / 4) * (b n : ℝ) + (ε / 4) * (b n : ℝ) := by
              nlinarith
        _ = (3 * ε / 4) * (b n : ℝ) := by ring
    have hlt : 3 * ε / 4 < ε := by nlinarith
    exact lt_of_le_of_lt hle hlt
  have habs_eq :
      |((b n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, (b i : ℝ) * y i| =
        |∑ i ∈ Finset.range n, (b i : ℝ) * y i| / (b n : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos), div_eq_mul_inv, mul_comm]
  have habs_lt : |((b n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, (b i : ℝ) * y i| < ε := by
    rw [habs_eq]
    simpa [hdecomp] using hnum_div
  simpa [Real.dist_eq] using habs_lt

end NNReal
