/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Series.SummationByParts
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional convergence and rearrangement of real series

The forward differences of the alternating harmonic terms give a series
whose ordered partial sums converge to `-1` and which fails to be
unconditionally summable. With the constant sequence one as the other
factor, this gives convergent inputs for summation by parts where one
weighted difference is summable and the complementary one fails to be.

The alternating series test gives convergence of ordered partial sums
for nonnegative decreasing terms tending to zero. Absolute convergence
ensures that every permutation is summable with the same sum.

## References

* Terence Tao, *Analysis II*, Section 4.3.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 2.6.
-/

open scoped BigOperators
open scoped Topology

/-- The alternating harmonic sequence tends to zero. -/
public theorem Real.tendsto_alternatingHarmonic :
    Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have hEq : ‖(-1 : ℝ) ^ n / (n + 1)‖ = (1 : ℝ) / (n + 1) := by
    calc
      ‖(-1 : ℝ) ^ n / (n + 1)‖ = ‖(-1 : ℝ) ^ n‖ / ‖(n + 1 : ℝ)‖ := norm_div _ _
      _ = (1 : ℝ) / (n + 1) := by
            have hnonneg : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
            simp [abs_of_nonneg hnonneg]
  exact hEq.le

/-- The forward differences of the alternating harmonic sequence are not unconditionally summable over the real numbers. -/
public theorem Real.not_summable_forwardDiff_alternatingHarmonic :
    ¬ Summable (fun n : ℕ => ((-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1))) := by
  intro hs
  have hsNorm : Summable (fun n : ℕ =>
      ‖(-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1)‖) :=
    hs.norm
  have hsHarmonicShift : Summable (fun n : ℕ => (1 : ℝ) / (n + 1)) := by
    refine Summable.of_nonneg_of_le ?hNonneg ?hLe hsNorm
    · intro n
      positivity
    · intro n
      have hEqNorm :
          ‖(-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1)‖
            = (1 : ℝ) / (n + 1) + 1 / (n + 2) := by
        calc
          ‖(-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1)‖
              = ‖(-1 : ℝ) ^ n * (-(1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)))‖ := by
                  congr 1
                  ring_nf
          _ = ‖(-1 : ℝ) ^ n‖ * ‖-(1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ))‖ := norm_mul _ _
          _ = ‖-(1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ))‖ := by simp
          _ = |1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)| := by rw [Real.norm_eq_abs, abs_neg]
          _ = (1 : ℝ) / (n + 1) + 1 / (n + 2) := by
                have hnonneg : (0 : ℝ) ≤ (1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)) := by positivity
                have habs : |1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)| =
                    1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ) := abs_of_nonneg hnonneg
                simpa [add_comm, add_left_comm, add_assoc] using habs
      rw [hEqNorm]
      have hnonnegSecond : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
      linarith
  have hsHarmonic : Summable (fun n : ℕ => (1 : ℝ) / n) := by
    have hsShift' : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using hsHarmonicShift
    exact (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / n) 1).1 hsShift'
  exact Real.not_summable_one_div_natCast hsHarmonic

/-- The forward differences of the explicitly defined alternating harmonic sequence are not summable. -/
private theorem alternatingHarmonic_forwardDiff_not_summable :
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬ Summable (fun n : ℕ => b (n + 1) - b n) := by
  intro b
  have hnotBase :
      ¬ Summable (fun n : ℕ =>
        ((-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1))) :=
    Real.not_summable_forwardDiff_alternatingHarmonic
  have hEqSeq :
      (fun n : ℕ =>
        b (n + 1) - b n) =
        (fun n : ℕ =>
          ((-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1))) := by
    funext n
    have hcast : ((n : ℝ) + 1 + 1) = ((n : ℝ) + 2) := by ring
    simp [b, Nat.cast_add, Nat.cast_one, hcast]
  simpa [hEqSeq] using hnotBase

/-- Weighting the forward differences of the alternating harmonic sequence by the constant one sequence does not make them summable. -/
private theorem constant_one_alternatingHarmonic_not_summable :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  intro a b
  have hnot : ¬ Summable (fun n : ℕ => b (n + 1) - b n) := by
    simpa [b] using alternatingHarmonic_forwardDiff_not_summable
  intro hsummableForward
  apply hnot
  simpa [a, b] using hsummableForward

/-- The constant one and alternating harmonic sequences have limits one and zero, with only the first weighted difference summable. -/
private theorem constant_one_alternatingHarmonic_limits :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  intro a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [a]
  · simpa [b] using Real.tendsto_alternatingHarmonic
  · simpa [a, b] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  · simpa [a, b] using
      constant_one_alternatingHarmonic_not_summable

/-- The partial sums of the forward differences of the alternating harmonic sequence tend to negative one. -/
private theorem constant_one_alternatingHarmonic_partialSums :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (-1 : ℝ)) := by
  intro a b
  have hData :
      Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
    simpa [a, b] using constant_one_alternatingHarmonic_limits
  rcases hData with ⟨ha, hb, hconv, _⟩
  have hpartial :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
        Filter.atTop
        (nhds (1 * 0 - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) :=
    Real.tendsto_sum_range_mul_forwardDiff a b 1 0 ha hb hconv
  have hsumZero : (∑' n : ℕ, (a (n + 1) - a n) * b n) = 0 := by
    simp [a]
  have ha0 : a 0 = (1 : ℝ) := by
    simp [a]
  have hb0 : b 0 = (1 : ℝ) := by
    simp [b]
  have hLimitEq :
      (-(a 0 * b 0) - ∑' n : ℕ, (a (n + 1) - a n) * b n) = (-1 : ℝ) := by
    rw [ha0, hb0, hsumZero]
    norm_num
  simpa [hLimitEq] using hpartial

/-- There exists a real sequence whose ordered range partial sums converge but which is not unconditionally summable. -/
public theorem Real.exists_tendsto_sum_range_not_summable :
    ∃ (f : ℕ → ℝ) (L : ℝ),
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds L) ∧
      ¬ Summable f := by
  let a : ℕ → ℝ := fun _ => 1
  let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
  let f : ℕ → ℝ := fun n => a (n + 1) * (b (n + 1) - b n)
  have hTendstoRaw :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
        Filter.atTop
        (nhds (-1 : ℝ)) := by
    simpa [a, b] using
      constant_one_alternatingHarmonic_partialSums
  have hNotSummableRaw :
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
    simpa [a, b] using
      constant_one_alternatingHarmonic_not_summable
  have hTendstoF :
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds (-1 : ℝ)) := by
    simpa [f] using hTendstoRaw
  have hNotSummableF : ¬ Summable f := by
    simpa [f] using hNotSummableRaw
  exact ⟨f, -1, hTendstoF, hNotSummableF⟩

/-- There exist convergent real sequences for which the first weighted difference is summable and the complementary weighted difference is not. -/
public theorem Real.exists_summationByParts_not_summable :
    ∃ (a b : ℕ → ℝ) (A B : ℝ),
      Filter.Tendsto a Filter.atTop (nhds A) ∧
      Filter.Tendsto b Filter.atTop (nhds B) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  let a : ℕ → ℝ := fun _ => 1
  let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
  have hData :
      Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
    simpa [a, b] using constant_one_alternatingHarmonic_limits
  rcases hData with ⟨ha, hb, hconv, hnotForward⟩
  exact ⟨a, b, 1, 0, ha, hb, hconv, hnotForward⟩



/-- An antitone nonnegative sequence tending to zero has convergent alternating partial sums. -/
public lemma Real.alternating_series_converges {x : ℕ → ℝ}
    (hmono : Antitone fun n : ℕ => x (n + 1))
    (hpos : ∀ n : ℕ, 0 ≤ x (n + 1))
    (hlim : Filter.Tendsto (fun n : ℕ => x (n + 1)) Filter.atTop (𝓝 0)) :
    ∃ l, Filter.Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * x (i + 1)) Filter.atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hmono.tendsto_alternating_series_of_tendsto_zero hlim
  refine ⟨-l, ?_⟩
  simpa [Finset.mul_sum, pow_succ, mul_left_comm, mul_comm, mul_assoc] using hl.const_mul (-1 : ℝ)

/-- Absolutely summable real series are invariant under permutations of their terms. -/
public lemma Real.absolute_convergence_rearrangement {x : ℕ → ℝ} {s : ℝ}
    (hs_abs : Summable fun n : ℕ => ‖x (n + 1)‖)
    (hs_sum : tsum (fun n : ℕ => x (n + 1)) = s) (σ : Equiv.Perm ℕ) :
    Summable (fun n : ℕ => x (σ n + 1)) ∧ tsum (fun n : ℕ => x (σ n + 1)) = s := by
  have hsum_perm_norm := hs_abs.comp_injective σ.injective
  refine ⟨hsum_perm_norm.of_norm, ?_⟩
  calc
    tsum (fun n : ℕ => x (σ n + 1)) = tsum (fun n : ℕ => x (n + 1)) := by
      simpa [Function.comp] using (Equiv.tsum_eq σ (f := fun n : ℕ => x (n + 1)))
    _ = s := hs_sum
