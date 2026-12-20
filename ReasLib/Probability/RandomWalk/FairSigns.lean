/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.PartialSum
public import ReasLib.Probability.Independence.Measurable
public import ReasLib.Probability.Martingale.PartialSum
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Data.EReal.Inv

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partial sums of independent fair signs

Independent integer-valued increments with probability one half at each of
`-1` and `1` are almost surely unit steps, and their real casts are integrable
with mean zero. The real partial sums are almost surely unbounded above.
Consequently, the integer partial sums cross each integer level infinitely
often and have limit superior `⊤` in the extended reals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

/-- Each fair-sign increment takes only the values `-1` and `1`
almost surely. -/
theorem ae_eq_negOne_or_eq_one_of_fairSigns (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (n : ℕ) :
    ∀ᵐ ω ∂μ, X n ω = (-1 : ℤ) ∨ X n ω = 1 := by
  let A : Set Ω := (X n) ⁻¹' {(-1 : ℤ)}
  let B : Set Ω := (X n) ⁻¹' {(1 : ℤ)}
  have hA_meas : MeasurableSet A := by
    simpa [A] using (hX_meas n) (measurableSet_singleton (-1 : ℤ))
  have hB_meas : MeasurableSet B := by
    simpa [B] using (hX_meas n) (measurableSet_singleton (1 : ℤ))
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro ω hωA hωB
    simp only [A, B, Set.mem_preimage, Set.mem_singleton_iff] at hωA hωB
    omega
  have h_union : μ (A ∪ B) = 1 := by
    calc
      μ (A ∪ B) = μ A + μ B := by
        simpa [A, B] using measure_union hAB_disj hB_meas
      _ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by rw [hX_neg n, hX_pos n]
      _ = 1 := by
        simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (ENNReal.add_halves (1 : ℝ≥0∞))
  have h_compl : μ ((A ∪ B)ᶜ) = 0 := by
    have h_fin : μ (A ∪ B) ≠ ∞ := by rw [h_union]; simp
    simpa [h_union, IsProbabilityMeasure.measure_univ] using
      measure_compl (hA_meas.union hB_meas) h_fin
  have h_ae_union : ∀ᵐ ω ∂μ, ω ∈ A ∪ B := by
    rw [ae_iff]
    exact h_compl
  filter_upwards [h_ae_union] with ω hω
  simpa [A, B] using hω

/-- Each real-valued increment is integrable because it is almost surely
bounded by `1` in absolute value. -/
theorem integrable_stepReal_of_fairSigns (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (n : ℕ) :
    Integrable (fun ω ↦ ((X n ω : ℤ) : ℝ)) μ := by
  have h_ae_bound :
      ∀ᵐ ω ∂μ, ‖((X n ω : ℤ) : ℝ)‖ ≤ 1 := by
    filter_upwards
      [ae_eq_negOne_or_eq_one_of_fairSigns (μ := μ) (X := X) hX_meas hX_neg hX_pos n]
      with ω hω
    rcases hω with hω | hω <;> simp [hω]
  -- A measurable real function dominated by an integrable constant is integrable.
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ h_ae_bound
  exact (measurable_stepReal X hX_meas n).aestronglyMeasurable

/-- The fair-sign increments have mean zero after casting to `ℝ`. -/
theorem integral_stepReal_eq_zero_of_fairSigns (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (n : ℕ) :
    ∫ ω, ((X n ω : ℤ) : ℝ) ∂μ = 0 := by
  let A : Set Ω := (X n) ⁻¹' {(-1 : ℤ)}
  let B : Set Ω := (X n) ⁻¹' {(1 : ℤ)}
  have hA_meas : MeasurableSet A := by
    simpa [A] using (hX_meas n) (measurableSet_singleton (-1 : ℤ))
  have hB_meas : MeasurableSet B := by
    simpa [B] using (hX_meas n) (measurableSet_singleton (1 : ℤ))
  have h_repr :
      (fun ω ↦ ((X n ω : ℤ) : ℝ)) =ᵐ[μ]
        fun ω ↦ A.indicator (fun _ ↦ (-1 : ℝ)) ω + B.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards
      [ae_eq_negOne_or_eq_one_of_fairSigns (μ := μ) (X := X) hX_meas hX_neg hX_pos n] with ω hω
    rcases hω with hω | hω
    · simp [A, B, hω]
    · simp [A, B, hω]
  -- Replace the increment by the two indicator pieces and evaluate the resulting integrals.
  calc
    ∫ ω, ((X n ω : ℤ) : ℝ) ∂μ =
        ∫ ω, (A.indicator (fun _ ↦ (-1 : ℝ)) ω + B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
          refine integral_congr_ae h_repr
    _ = ∫ ω, A.indicator (fun _ ↦ (-1 : ℝ)) ω ∂μ
          + ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [integral_add]
            · exact (integrable_const (-1 : ℝ)).indicator hA_meas
            · exact (integrable_const (1 : ℝ)).indicator hB_meas
    _ = μ.real A * (-1 : ℝ) + μ.real B * (1 : ℝ) := by
          rw [integral_indicator_const (-1 : ℝ) hA_meas, integral_indicator_const (1 : ℝ) hB_meas]
          simp [smul_eq_mul, mul_comm]
    _ = (((2 : ℝ≥0∞)⁻¹).toReal) * (-1 : ℝ) + (((2 : ℝ≥0∞)⁻¹).toReal) * (1 : ℝ) := by
          rw [Measure.real_def, Measure.real_def, hX_neg n, hX_pos n]
    _ = 0 := by norm_num

/-- Independent measurable integer increments assigning mass one half to `1` take that value
infinitely often almost surely after shifting by one, so their real casts do not converge to `0`. -/
private theorem ae_not_tendsto_zero_stepReal_tail_of_independent_fairSigns (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (h_indep : iIndepFun X μ)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂μ, ¬ Tendsto (fun n ↦ ((X (n + 1) ω : ℤ) : ℝ)) atTop (nhds 0) := by
  let Y : ℕ → Ω → ℤ := fun n ω ↦ X (n + 1) ω
  let A : ℕ → Set Ω := fun n ↦ (Y n) ⁻¹' ({(1 : ℤ)} : Set ℤ)
  have hY_meas : ∀ n, Measurable (Y n) := by
    intro n
    simpa [Y] using hX_meas (n + 1)
  have hY_indep : iIndepFun Y μ := by
    simpa [Y] using h_indep.precomp Nat.succ_injective
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    simpa [A] using hY_meas n (measurableSet_singleton (1 : ℤ))
  have hA_indep : iIndepSet A μ :=
    iIndepFun.iIndepSet_preimage μ Y hY_meas hY_indep (fun _ ↦ {(1 : ℤ)})
      (fun _ ↦ measurableSet_singleton 1)
  have hA_sum : (∑' n, μ (A n)) = ∞ := by
    simp [A, Y, hX_pos]
  have hA_limsup : μ (limsup A atTop) = 1 :=
    measure_limsup_eq_one hA_meas hA_indep hA_sum
  have hA_full : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop := by
    rw [ae_iff]
    change μ ((limsup A atTop)ᶜ) = 0
    have h_meas : MeasurableSet (limsup A atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      refine MeasurableSet.iInter ?_
      intro n
      refine MeasurableSet.iUnion ?_
      intro i
      refine MeasurableSet.iUnion ?_
      intro _
      simpa using hA_meas i
    have h_fin : μ (limsup A atTop) ≠ ∞ := by rw [hA_limsup]; simp
    simpa [hA_limsup, IsProbabilityMeasure.measure_univ] using measure_compl h_meas h_fin
  filter_upwards [hA_full] with ω hω hconv
  have hfreq_one : ∃ᶠ n in atTop, Y n ω = 1 := by
    simpa [A, mem_limsup_iff_frequently_mem] using hω
  have h_eventually_small :
      ∀ᶠ n in atTop, |((Y n ω : ℤ) : ℝ)| < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, Y] using
      hconv.eventually (Metric.ball_mem_nhds (0 : ℝ) (show 0 < (1 / 2 : ℝ) by norm_num))
  have h_eventually_ne_one : ∀ᶠ n in atTop, Y n ω ≠ 1 := by
    filter_upwards [h_eventually_small] with n hn hEq
    have : |(((1 : ℤ) : ℝ))| < (1 / 2 : ℝ) := by simpa [hEq] using hn
    norm_num at this
  exact hfreq_one h_eventually_ne_one

/-- The real-valued partial sums of a fair-sign walk are almost surely
unbounded above. -/
theorem ae_not_bddAbove_randomWalkProcess_of_fairSigns (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (h_indep : iIndepFun X μ)
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂μ, ¬ BddAbove (Set.range fun n : ℕ => ((randomWalkProcess X n ω : ℤ) : ℝ)) := by
  let stepReal : ℕ → Ω → ℝ := fun n ω ↦ ((X n ω : ℤ) : ℝ)
  let walkReal : ℕ → Ω → ℝ := fun n ω ↦ ((randomWalkProcess X n ω : ℤ) : ℝ)
  let shiftedWalkReal : ℕ → Ω → ℝ := fun n ω ↦ walkReal (n + 1) ω
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    Filtration.natural stepReal (fun n ↦ (measurable_stepReal X hX_meas n).stronglyMeasurable)
  have hstep_indep : iIndepFun stepReal μ := by
    exact h_indep.comp (fun _ z ↦ (z : ℝ)) (fun _ ↦ by fun_prop)
  have hint_step : ∀ n, Integrable (stepReal n) μ := by
    intro n
    simpa [stepReal] using
      integrable_stepReal_of_fairSigns (μ := μ) (X := X) hX_meas hX_neg hX_pos n
  have hshift : shiftedWalkReal = shiftedPartialSum stepReal := by
    funext n ω
    simp [shiftedWalkReal, walkReal, randomWalkProcess, shiftedPartialSum, partialSum, stepReal]
  have hmart : Martingale shiftedWalkReal ℱ μ := by
    rw [hshift]
    exact martingale_shiftedPartialSum_of_mean_zero
      (fun n ↦ measurable_stepReal X hX_meas n) hint_step
      (fun n ↦ integral_stepReal_eq_zero_of_fairSigns μ X hX_meas hX_neg hX_pos n)
      hstep_indep
  have hbdd_diff : ∀ᵐ ω ∂μ, ∀ i, |shiftedWalkReal (i + 1) ω - shiftedWalkReal i ω| ≤ 1 := by
    filter_upwards
      [ae_all_iff.2 fun i ↦
        ae_eq_negOne_or_eq_one_of_fairSigns (μ := μ) (X := X) hX_meas hX_neg hX_pos (i + 1)]
      with ω hω i
    have hdiff_eq :
        shiftedWalkReal (i + 1) ω - shiftedWalkReal i ω = ((X (i + 1) ω : ℤ) : ℝ) := by
      change ((randomWalkProcess X (i + 1 + 1) ω : ℤ) : ℝ) -
          ((randomWalkProcess X (i + 1) ω : ℤ) : ℝ) = ((X (i + 1) ω : ℤ) : ℝ)
      simpa using randomWalkProcess_real_increment X (i + 1) ω
    rcases hω i with hEq | hEq
    · rw [hdiff_eq, hEq]
      norm_num
    · rw [hdiff_eq, hEq]
      norm_num
  have h_no_conv :
      ∀ᵐ ω ∂μ, ¬ ∃ c, Tendsto (fun n ↦ shiftedWalkReal n ω) atTop (nhds c) := by
    filter_upwards
      [ae_not_tendsto_zero_stepReal_tail_of_independent_fairSigns (μ := μ) (X := X)
        hX_meas h_indep hX_pos]
      with ω hω hconv
    rcases hconv with ⟨c, hconv⟩
    have htail : Tendsto (fun n ↦ shiftedWalkReal (n + 1) ω) atTop (nhds c) :=
      hconv.comp (tendsto_add_atTop_nat 1)
    have hdiff :
        Tendsto (fun n ↦ shiftedWalkReal (n + 1) ω - shiftedWalkReal n ω) atTop (nhds 0) := by
      simpa using htail.sub hconv
    have hdiff_fun :
        (fun n ↦ shiftedWalkReal (n + 1) ω - shiftedWalkReal n ω) =
          fun n ↦ stepReal (n + 1) ω := by
      funext n
      change ((randomWalkProcess X (n + 1 + 1) ω : ℤ) : ℝ) -
          ((randomWalkProcess X (n + 1) ω : ℤ) : ℝ) = ((X (n + 1) ω : ℤ) : ℝ)
      simpa using randomWalkProcess_real_increment X (n + 1) ω
    have hstep : Tendsto (fun n ↦ stepReal (n + 1) ω) atTop (nhds 0) := by
      simpa [hdiff_fun] using hdiff
    exact hω hstep
  have hbdd_iff :
      ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ shiftedWalkReal n ω) ↔
        ∃ c, Tendsto (fun n ↦ shiftedWalkReal n ω) atTop (nhds c) :=
    hmart.submartingale.bddAbove_iff_exists_tendsto (R := 1) hbdd_diff
  have h_not_bddAbove_shifted :
      ∀ᵐ ω ∂μ, ¬ BddAbove (Set.range fun n ↦ shiftedWalkReal n ω) := by
    filter_upwards [hbdd_iff, h_no_conv] with ω hω hω'
    intro hbdd
    exact hω' (hω.mp hbdd)
  -- The unshifted range contains the shifted range, so lack of an upper bound propagates back.
  filter_upwards [h_not_bddAbove_shifted] with ω hω
  intro hbdd
  apply hω
  exact hbdd.mono <| by
    rintro y ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩

/-- Almost surely, every integer level is crossed infinitely
often by the random-walk partial sums. This is the threshold-event reformulation of
`limsup S_n = ∞`. -/
theorem ae_infinite_partial_sum_ge_of_independent_fair_signs (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (h_indep : iIndepFun X μ)
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂μ, ∀ M : ℤ, Set.Infinite {n : ℕ | M ≤ randomWalkProcess X n ω} := by
  have h_tail_unbounded :
      ∀ N : ℕ, ∀ᵐ ω ∂μ,
        ¬ BddAbove (Set.range fun k : ℕ =>
          ((randomWalkProcess (fun j ω ↦ X (N + j) ω) k ω : ℤ) : ℝ)) := by
    intro N
    -- Every tail sequence is again an independent fair-sign family.
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      ae_not_bddAbove_randomWalkProcess_of_fairSigns
        (μ := μ) (X := fun j ω ↦ X (N + j) ω)
        (fun j ↦ hX_meas (N + j))
        (h_indep.precomp (by
          intro a b h
          exact Nat.add_left_cancel h))
        (fun j ↦ hX_neg (N + j))
        (fun j ↦ hX_pos (N + j))
  have h_all_tail_unbounded :
      ∀ᵐ ω ∂μ, ∀ N : ℕ,
        ¬ BddAbove (Set.range fun k : ℕ =>
          ((randomWalkProcess (fun j ω' ↦ X (N + j) ω') k ω : ℤ) : ℝ)) :=
    ae_all_iff.2 h_tail_unbounded
  filter_upwards [h_all_tail_unbounded] with ω hω
  intro M
  have hfreq : ∃ᶠ n in atTop, M ≤ randomWalkProcess X n ω := by
    rw [frequently_atTop]
    -- From any starting time `N`, the tail walk can climb above the translated threshold.
    intro N
    have hN := hω N
    rcases not_bddAbove_iff'.1 hN (M - randomWalkProcess X N ω : ℝ) with
      ⟨tailVal, ⟨k, hk⟩, hy⟩
    refine ⟨N + k, Nat.le_add_right N k, ?_⟩
    have hy' : (M : ℝ) < (randomWalkProcess X N ω : ℝ) + tailVal := by
      linarith
    have hsplit := randomWalkProcess_add X N k ω
    exact le_of_lt <| by
      rw [← hk] at hy'
      have hyInt :
          (M : ℝ) <
            ((randomWalkProcess X N ω +
              randomWalkProcess (fun j ω' ↦ X (N + j) ω') k ω : ℤ) : ℝ) := by
        simpa [Int.cast_add] using hy'
      have hyInt' :
          M < randomWalkProcess X N ω +
            randomWalkProcess (fun j ω' ↦ X (N + j) ω') k ω := by
        exact_mod_cast hyInt
      simpa [hsplit, add_comm, add_left_comm, add_assoc] using hyInt'
  exact (Nat.frequently_atTop_iff_infinite).1 hfreq

-- Proof sketch: upgrade the companion threshold statement to frequent threshold crossings and then
-- apply the order-theoretic characterization `EReal.eq_top_iff_forall_lt`.
/-- If `(X n)` is an independent family of fair-sign integer-valued random
variables, then the random-walk partial sums satisfy `limsup S_n = ∞` almost surely. Here
`randomWalkProcess X n = X 0 + ⋯ + X (n - 1)`, so this is the canonical `0`-based version of
the textbook statement. -/
theorem ae_limsup_randomWalkProcess_eq_top_of_fairSigns (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n))
    (h_indep : iIndepFun X μ)
    (hX_neg : ∀ n : ℕ, μ ((X n) ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n : ℕ, μ ((X n) ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂μ, limsup (fun n ↦ (((randomWalkProcess X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards
    [ae_infinite_partial_sum_ge_of_independent_fair_signs (μ := μ) (X := X) hX_meas h_indep
      hX_neg hX_pos] with ω hω
  rw [EReal.eq_top_iff_forall_lt]
  intro N
  let M : ℤ := Int.ceil N + 1
  have hM_freq :
      ∃ᶠ n in atTop, ((((M : ℤ) : ℝ) : EReal)) ≤
        (((randomWalkProcess X n ω : ℤ) : ℝ) : EReal) := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine (hω M).mono ?_
    intro n hn
    exact_mod_cast hn
  have hM_le :
      ((((M : ℤ) : ℝ) : EReal)) ≤
        limsup (fun n ↦ (((randomWalkProcess X n ω : ℤ) : ℝ) : EReal)) atTop :=
    (le_limsup_iff').2 fun z hz ↦ hM_freq.mono fun n hn ↦ le_trans hz.le hn
  have hNM : (N : EReal) < (((M : ℤ) : ℝ) : EReal) := by
    have hNM_real : N < (M : ℝ) := by
      calc
        N ≤ (Int.ceil N : ℝ) := by exact_mod_cast Int.le_ceil N
        _ < (Int.ceil N : ℝ) + 1 := by linarith
        _ = (M : ℝ) := by
          dsimp [M]
          norm_num
    exact_mod_cast hNM_real
  exact hNM.trans_le hM_le

end ProbabilityTheory
