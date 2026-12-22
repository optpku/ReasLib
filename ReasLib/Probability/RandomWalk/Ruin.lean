/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Martingale.Exponential

import ReasLib.Probability.Martingale.OptionalStopping
import ReasLib.Probability.Process.Stopping
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict ruin probabilities for random walks

`ruinProbability` is the probability that the initial capital plus the partial sum
of the increments ever falls below zero. For i.i.d. increments of positive mean,
a nonzero root `θ` of the cumulant-generating function in the interval of exponential
integrability gives the bound `exp (θ * k)` for initial capital `k`. For steps in
`{-1, 1}` and natural initial capital, optional stopping gives the exact probability
`exp (θ * (k + 1))`, since the first negative capital is `-1`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 10.
-/

public section

open MeasureTheory Filter
open scoped BigOperators ProbabilityTheory Topology ENNReal ENat

namespace ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The ruin probability for initial capital `k₀`, written on a probability space as the
probability that the shifted partial-sum process ever becomes negative. -/
@[expose] def ruinProbability (Y : ℕ → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (k₀ : ℝ) : ℝ :=
  μ.real {ω | ∃ n : ℕ, partialSum Y n ω + k₀ < 0}

/-- The ruin probability is the real-valued probability of the event that the capital process
crosses below zero. -/
@[simp] theorem ruinProbability_def {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (k₀ : ℝ) :
    ruinProbability Y μ k₀ =
      μ.real {ω | ∃ n : ℕ, partialSum Y n ω + k₀ < 0} :=
  rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Y : ℕ → Ω → ℝ}
variable {δ : ℝ}

/-- If ruin occurs by time `N`, then the running maximum of the
 exponential martingale up to time `N` crosses the Cramér-Lundberg threshold
 `exp (-θ⋆ k₀)`. -/
private theorem finiteHorizonRuinEvent_subset_runningMaxThreshold {θStar k₀ : ℝ}
    (hY_exp_int : ∀ θ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0) (N : ℕ) :
    {ω | ∃ n ≤ N, partialSum Y n ω + k₀ < 0} ⊆
      {ω |
        Real.exp (-θStar * k₀) ≤
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ expPartialSum Y μ θStar k ω)} := by
  have hθStar_neg : θStar < 0 :=
    cgf_root_neg_of_mean_pos (X := Y 0) (μ := μ) (δ := δ) hY_exp_int hY_mean_pos
      hθStar hroot hθStar_ne
  intro ω hω
  rcases hω with ⟨n, hnN, hruin⟩
  have hthreshold_lt :
      Real.exp (-θStar * k₀) <
        expPartialSum Y μ θStar n ω := by
    have hexp_lt :
        Real.exp (-θStar * k₀) < Real.exp (θStar * partialSum Y n ω) := by
      apply Real.exp_lt_exp.mpr
      have hcapital : partialSum Y n ω < -k₀ := by linarith
      simpa only [mul_neg, neg_mul] using mul_lt_mul_of_neg_left hcapital hθStar_neg
    calc
      Real.exp (-θStar * k₀) < Real.exp (θStar * partialSum Y n ω) := hexp_lt
      _ = expPartialSum Y μ θStar n ω := by
        rw [expPartialSum_apply, hroot]
        simp
  have hle_sup :
      expPartialSum Y μ θStar n ω ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ expPartialSum Y μ θStar k ω) := by
    exact Finset.le_sup' (fun k ↦ expPartialSum Y μ θStar k ω) <|
      Finset.mem_range.mpr (Nat.lt_succ_of_le hnN)
  -- Compare the threshold with the ruin-time stage and then with the running maximum.
  exact hthreshold_lt.le.trans hle_sup

/-- Doob's maximal inequality for the positive exponential martingale
bounds the probability of strict ruin by time `N` by `exp (θStar * k₀)`. -/
private theorem finiteHorizonRuinProbability_le_exp_cgfRoot {θStar k₀ : ℝ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : ∀ θ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, partialSum Y n ω + k₀ < 0} ≤ Real.exp (θStar * k₀) := by
  let A : Set Ω := {ω | ∃ n ≤ N, partialSum Y n ω + k₀ < 0}
  let B : Set Ω := {ω |
    Real.exp (-θStar * k₀) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ expPartialSum Y μ θStar k ω)}
  have hsubset : A ⊆ B :=
    finiteHorizonRuinEvent_subset_runningMaxThreshold (Y := Y) (μ := μ) (δ := δ)
      hY_exp_int hY_mean_pos hθStar hroot hθStar_ne N
  have hmart :=
    expPartialSum_martingale (Y := Y) (μ := μ) (hY_meas := hY_meas)
      (δ := δ) hY_indep hY_ident (hY_exp_int θStar hθStar) hθStar
  have hnonneg : 0 ≤ expPartialSum Y μ θStar := by
    intro n ω
    rw [expPartialSum_apply]
    positivity
  have hε_nonneg : 0 ≤ Real.exp (-θStar * k₀) := by
    positivity
  let ε : NNReal := ⟨Real.exp (-θStar * k₀), hε_nonneg⟩
  let Bmax : Set Ω := {ω |
    (ε : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ expPartialSum Y μ θStar k ω)}
  have hB_eq : B = Bmax := rfl
  have hmax :=
    MeasureTheory.maximal_ineq (μ := μ)
      (f := expPartialSum Y μ θStar) hmart.submartingale hnonneg
      (ε := ε) N
  have hsetIntegral_le :
      ∫ ω in B, expPartialSum Y μ θStar N ω ∂μ ≤
        ∫ ω, expPartialSum Y μ θStar N ω ∂μ := by
    -- The stopped-set integral is bounded by the full expectation because `Z_N^{θ⋆}` is
    -- pointwise nonnegative.
    refine MeasureTheory.setIntegral_le_integral (hfi := hmart.integrable N) ?_
    filter_upwards with ω
    rw [expPartialSum_apply]
    positivity
  have hscaled_B :
      ENNReal.ofNNReal ε * μ B ≤ ENNReal.ofReal (1 : ℝ) := by
    -- Replace the restricted integral by the total expectation `E[Z_N^{θ⋆}] = 1`.
    have hmax' :
        ENNReal.ofNNReal ε * μ Bmax ≤
          ENNReal.ofReal
            (∫ ω in Bmax, expPartialSum Y μ θStar N ω ∂μ) := by
      simpa [Bmax] using hmax
    rw [hB_eq]
    refine le_trans hmax' ?_
    exact ENNReal.ofReal_le_ofReal <| by
      calc
        ∫ ω in B, expPartialSum Y μ θStar N ω ∂μ
            ≤ ∫ ω, expPartialSum Y μ θStar N ω ∂μ := hsetIntegral_le
        _ = 1 := integral_expPartialSum (Y := Y) (μ := μ) hY_meas
          hY_indep hY_ident (hY_exp_int θStar hθStar) N
  have hscaled_A :
      ENNReal.ofNNReal ε * μ A ≤ ENNReal.ofReal (1 : ℝ) := by
    -- Shrink the maximal-event bound back to the finite ruin event using the pathwise subset.
    calc
      ENNReal.ofNNReal ε * μ A
          ≤ ENNReal.ofNNReal ε * μ B := by
            gcongr
      _ ≤ ENNReal.ofReal (1 : ℝ) := hscaled_B
  have hscaled_A_real : Real.exp (-θStar * k₀) * μ.real A ≤ 1 := by
    -- Convert the ENNReal inequality into a real-valued inequality on probabilities.
    have hscaled_A_toReal :
        (ENNReal.ofNNReal ε * μ A).toReal ≤
          (ENNReal.ofReal (1 : ℝ)).toReal :=
      ENNReal.toReal_mono (by simp) hscaled_A
    have hscaled_A_real' :
        (ENNReal.ofNNReal ε).toReal * μ.real A ≤ 1 := by
      simpa [A, Measure.real_def, ENNReal.toReal_mul] using hscaled_A_toReal
    calc
      Real.exp (-θStar * k₀) * μ.real A =
          (ENNReal.ofNNReal ε).toReal * μ.real A := rfl
      _ ≤ 1 := hscaled_A_real'
  have hthreshold_pos : 0 < Real.exp (-θStar * k₀) := by
    positivity
  have hprob_le_inv : μ.real A ≤ 1 / Real.exp (-θStar * k₀) := by
    exact (le_div_iff₀ hthreshold_pos).2 (by simpa [mul_comm] using hscaled_A_real)
  -- Rewrite the reciprocal threshold back into `exp (θ⋆ k₀)`.
  calc
    μ.real A ≤ 1 / Real.exp (-θStar * k₀) := hprob_le_inv
    _ = Real.exp (θStar * k₀) := by
      rw [show -θStar * k₀ = -(θStar * k₀) by ring, Real.exp_neg]
      simp

/-- For measurable i.i.d. increments of positive mean, a nonzero cumulant-generating function
root `θStar` in the exponential-integrability interval bounds the strict-ruin probability from
capital `k₀` by `exp (θStar * k₀)`. -/
theorem ruinProbability_le_exp_cgf_root {θStar k₀ : ℝ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : ∀ θ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0) :
    ruinProbability Y μ k₀ ≤ Real.exp (θStar * k₀) := by
  let A : ℕ → Set Ω := fun N ↦ {ω | ∃ n ≤ N, partialSum Y n ω + k₀ < 0}
  have hmono : Monotone A := by
    intro m n hmn ω hω
    rcases hω with ⟨k, hkm, hkruin⟩
    exact ⟨k, Nat.le_trans hkm hmn, hkruin⟩
  have hmeasure_union_le :
      μ (⋃ N, A N) ≤ ENNReal.ofReal (Real.exp (θStar * k₀)) := by
    -- Bound the union measure by the supremum of the uniformly bounded finite-horizon measures.
    rw [hmono.measure_iUnion]
    refine iSup_le fun N ↦ ?_
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal <|
      finiteHorizonRuinProbability_le_exp_cgfRoot (Y := Y) (μ := μ) (δ := δ) hY_meas hY_indep
        hY_ident hY_exp_int hY_mean_pos hθStar hroot hθStar_ne N
  have hreal_union_le : μ.real (⋃ N, A N) ≤ Real.exp (θStar * k₀) := by
    -- Convert the increasing-union bound back to the real-valued ruin probability.
    have hmeasure_union_toReal :
        (μ (⋃ N, A N)).toReal ≤ (ENNReal.ofReal (Real.exp (θStar * k₀))).toReal :=
      ENNReal.toReal_mono (by simp) hmeasure_union_le
    have hcoeff :
        (ENNReal.ofReal (Real.exp (θStar * k₀))).toReal = Real.exp (θStar * k₀) := by
      exact ENNReal.toReal_ofReal (by positivity)
    simpa [Measure.real_def, hcoeff] using hmeasure_union_toReal
  have hruin_union :
      {ω | ∃ n : ℕ, partialSum Y n ω + k₀ < 0} = ⋃ N, A N := by
    ext ω
    constructor
    · rintro ⟨n, hruin⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨n, le_rfl, hruin⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨N, hN⟩
      rcases hN with ⟨n, hnN, hruin⟩
      exact ⟨n, hruin⟩
  -- Rewrite the infinite-horizon ruin event as the increasing union of the finite-horizon events.
  rw [ruinProbability_def, hruin_union]
  exact hreal_union_le

omit [MeasurableSpace Ω] in
/-- Along a path whose increments are all `±1`, every partial sum is
an integer-valued real number. -/
private theorem partialSum_integerValued_of_twoPoint {ω : Ω}
    (hω : ∀ n, Y n ω = -1 ∨ Y n ω = 1) :
    ∀ n : ℕ, ∃ z : ℤ, partialSum Y n ω = (z : ℝ) := by
  intro n
  induction n with
  | zero =>
      -- The empty partial sum is the integer `0`.
      refine ⟨0, by simp [partialSum]⟩
  | succ n ih =>
      rcases ih with ⟨z, hz⟩
      have hsucc : partialSum Y (n + 1) ω = partialSum Y n ω + Y n ω := by
        rw [partialSum_apply, partialSum_apply]
        simpa using (Finset.sum_range_succ (fun i : ℕ ↦ Y i ω) n)
      -- The next partial sum changes by exactly one integer step.
      rcases hω n with hstep | hstep
      · refine ⟨z - 1, ?_⟩
        rw [hsucc, hz, hstep]
        simp [sub_eq_add_neg]
      · refine ⟨z + 1, ?_⟩
        rw [hsucc, hz, hstep]
        rw [Int.cast_add]
        norm_num

omit [IsProbabilityMeasure μ] in
/-- Coordinatewise almost-everywhere equality of two increment
processes transports to almost-everywhere equality of all finite partial sums. -/
private theorem partialSum_ae_eq_of_incrementModification {Y1 Y2 : ℕ → Ω → ℝ}
    (hYY : ∀ n, Y1 n =ᵐ[μ] Y2 n) :
    ∀ᵐ ω ∂μ, ∀ n, partialSum Y1 n ω = partialSum Y2 n ω := by
  have hAll : ∀ᵐ ω ∂μ, ∀ n, Y1 n ω = Y2 n ω := by
    simpa using (ae_all_iff.2 hYY)
  filter_upwards [hAll] with ω hω n
  rw [partialSum_apply, partialSum_apply]
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact hω j

omit [IsProbabilityMeasure μ] in
/-- Coordinatewise almost-everywhere equality of two increment
processes transports the strict-ruin event for a fixed initial capital. -/
private theorem ruinEvent_ae_eq_of_incrementModification {Y1 Y2 : ℕ → Ω → ℝ}
    (hYY : ∀ n, Y1 n =ᵐ[μ] Y2 n) (k₀ : ℝ) :
    {ω | ∃ n : ℕ, partialSum Y1 n ω + k₀ < 0} =ᵐ[μ]
      {ω | ∃ n : ℕ, partialSum Y2 n ω + k₀ < 0} := by
  filter_upwards [partialSum_ae_eq_of_incrementModification (μ := μ) hYY] with ω hω
  -- Rewrite the strict-ruin witness through the a.e. equality of all partial sums.
  apply propext
  constructor
  · rintro ⟨n, hruin⟩
    exact ⟨n, by simpa [hω n] using hruin⟩
  · rintro ⟨n, hruin⟩
    exact ⟨n, by simpa [hω n] using hruin⟩

/-- Coordinatewise almost-everywhere equality of two increment
processes preserves the ruin probability for any fixed initial capital. -/
theorem ruinProbability_congr {Y1 Y2 : ℕ → Ω → ℝ}
    (hYY : ∀ n, Y1 n =ᵐ[μ] Y2 n) (k₀ : ℝ) :
    ruinProbability Y1 μ k₀ = ruinProbability Y2 μ k₀ := by
  -- Rewrite the ruin event through the a.e.-equality of all finite partial sums.
  exact measureReal_congr (ruinEvent_ae_eq_of_incrementModification hYY k₀)

omit [IsProbabilityMeasure μ] in
/-- A coordinatewise almost-everywhere modification preserves the
`±1` support condition. -/
private theorem twoPoint_ae_of_ae_eq {Y1 Y2 : ℕ → Ω → ℝ}
    (hYY : ∀ n, Y1 n =ᵐ[μ] Y2 n)
    (h_two_point : ∀ n, ∀ᵐ ω ∂μ, Y1 n ω = -1 ∨ Y1 n ω = 1) :
    ∀ n, ∀ᵐ ω ∂μ, Y2 n ω = -1 ∨ Y2 n ω = 1 := by
  intro n
  filter_upwards [hYY n, h_two_point n] with ω hω hstep
  -- Replace the modified increment by the original one inside the two-point alternative.
  simpa [hω] using hstep

omit [MeasurableSpace Ω] in
/-- On a path with `±1` increments, strict ruin by time `N` from
capital `k₀` is equivalent to the shifted capital hitting `0` by time `N`. -/
private theorem finiteRuin_iff_shiftedHitZero_of_twoPoint {ω : Ω} {k₀ N : ℕ}
    (hω : ∀ n, Y n ω = -1 ∨ Y n ω = 1) :
    (∃ n ≤ N, partialSum Y n ω + (k₀ : ℝ) < 0) ↔
      ∃ n ≤ N, partialSum Y n ω + ((k₀ : ℝ) + 1) = 0 := by
  constructor
  · intro hruin
    set n₀ : ℕ := Nat.find hruin with hn₀_def
    have hn₀_le : n₀ ≤ N := (Nat.find_spec hruin).1
    have hn₀_ruin : partialSum Y n₀ ω + (k₀ : ℝ) < 0 := (Nat.find_spec hruin).2
    have hn₀_ne_zero : n₀ ≠ 0 := by
      intro hn₀_zero
      have hnot : ¬ (partialSum Y 0 ω + (k₀ : ℝ) < 0) := by
        simp [partialSum]
      have hruin_zero : partialSum Y 0 ω + (k₀ : ℝ) < 0 := by
        simpa [hn₀_zero] using hn₀_ruin
      exact hnot hruin_zero
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne_zero
    have hn₀_le' : m + 1 ≤ N := by
      simpa [hm] using hn₀_le
    have hn₀_ruin' : partialSum Y (m + 1) ω + (k₀ : ℝ) < 0 := by
      simpa [hm] using hn₀_ruin
    have hm_not_ruin : ¬ partialSum Y m ω + (k₀ : ℝ) < 0 := by
      intro hm_ruin
      have hminimal : Nat.find hruin ≤ m :=
        Nat.find_min' hruin ⟨Nat.le_trans (Nat.le_succ m) hn₀_le', hm_ruin⟩
      omega
    have hm_nonneg : 0 ≤ partialSum Y m ω + (k₀ : ℝ) := by
      linarith
    have hsucc : partialSum Y (m + 1) ω = partialSum Y m ω + Y m ω := by
      rw [partialSum_apply, partialSum_apply]
      simpa using (Finset.sum_range_succ (fun i : ℕ ↦ Y i ω) m)
    rcases hω m with hstep | hstep
    · have hm_lt_one : partialSum Y m ω + (k₀ : ℝ) < 1 := by
        rw [hsucc, hstep] at hn₀_ruin'
        linarith
      rcases partialSum_integerValued_of_twoPoint (Y := Y) (ω := ω) hω m with ⟨z, hz⟩
      have hz_nonneg : (0 : ℤ) ≤ z + k₀ := by
        have hreal : (0 : ℝ) ≤ (((z + k₀ : ℤ) : ℝ)) := by
          simpa [hz] using hm_nonneg
        exact_mod_cast hreal
      have hz_lt_one : z + k₀ < 1 := by
        have hreal : (((z + k₀ : ℤ) : ℝ)) < (1 : ℝ) := by
          simpa [hz] using hm_lt_one
        exact_mod_cast hreal
      have hz_zero : z + k₀ = 0 := by
        omega
      have hprev_zero : partialSum Y m ω + (k₀ : ℝ) = 0 := by
        have hreal : (((z + k₀ : ℤ) : ℝ)) = 0 := by
          exact_mod_cast hz_zero
        simpa [hz] using hreal
      refine ⟨m + 1, hn₀_le', ?_⟩
      rw [hsucc, hstep]
      linarith
    · rw [hsucc, hstep] at hn₀_ruin'
      linarith
  · rintro ⟨n, hn, hhit⟩
    refine ⟨n, hn, ?_⟩
    linarith

/-- The shifted capital process used to replace strict ruin by a hit
of `0` in the `±1`-valued case. -/
private def shiftedCapitalProcess (Y : ℕ → Ω → ℝ) (k₀ : ℕ) : ℕ → Ω → ℝ :=
  fun n ω ↦ partialSum Y n ω + ((k₀ : ℝ) + 1)

/-- The exact-hit event of the shifted capital process. -/
private def shiftedHitEvent (Y : ℕ → Ω → ℝ) (k₀ : ℕ) : Set Ω :=
  {ω | ∃ n : ℕ, shiftedCapitalProcess Y k₀ n ω = 0}

/-- The bounded-horizon exact-hit event of the shifted capital
process. -/
private def finiteShiftedHitEvent (Y : ℕ → Ω → ℝ) (k₀ : ℕ) (N : ℕ) : Set Ω :=
  {ω | ∃ n ≤ N, shiftedCapitalProcess Y k₀ n ω = 0}

/-- The exponential transform of the shifted capital process. -/
private def shiftedCapitalExponentialProcess
    (Y : ℕ → Ω → ℝ) (θStar : ℝ) (k₀ : ℕ) : ℕ → Ω → ℝ :=
  fun n ω ↦ Real.exp (θStar * shiftedCapitalProcess Y k₀ n ω)

/-- The no-hit remainder term at finite horizon `N`. -/
private def shiftedExponentialRemainder
    (Y : ℕ → Ω → ℝ) (θStar : ℝ) (k₀ : ℕ) (N : ℕ) : Ω → ℝ :=
  (finiteShiftedHitEvent Y k₀ N)ᶜ.indicator (shiftedCapitalExponentialProcess Y θStar k₀ N)

/-- Each stage of the shifted capital process is measurable. -/
private theorem shiftedCapitalProcessMeasurable
    (hY_meas : ∀ n, Measurable (Y n)) {k₀ : ℕ} :
    ∀ n, Measurable (shiftedCapitalProcess Y k₀ n) := by
  intro n
  -- Each shifted capital is the measurable partial sum plus a constant offset.
  exact (partialSum_measurable Y hY_meas n).add measurable_const

/-- The shifted capital process is adapted to the natural filtration
of the partial sums. -/
private theorem shiftedCapitalProcessAdapted
    (hY_meas : ∀ n, Measurable (Y n)) {k₀ : ℕ} :
    Adapted (Filtration.natural (partialSum Y)
      (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)) (shiftedCapitalProcess Y k₀) := by
  let ℱ := Filtration.natural (partialSum Y)
    (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  let hS : Adapted ℱ (partialSum Y) :=
    (Filtration.stronglyAdapted_natural
      (u := partialSum Y) (hum := fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)).adapted
  intro n
  -- The natural filtration already sees `partialSum Y n`, so the shifted version is adapted too.
  exact (hS n).add measurable_const

omit [IsProbabilityMeasure μ] in
/-- The shifted exponential process is a fixed scalar multiple of the
Cramér-Lundberg exponential martingale once `cgf (Y 0) μ θ⋆ = 0`. -/
private theorem shiftedCapitalExponentialProcess_apply {θStar : ℝ} {k₀ : ℕ}
    (hroot : cgf (Y 0) μ θStar = 0) :
    ∀ n ω,
      shiftedCapitalExponentialProcess Y θStar k₀ n ω =
        Real.exp (θStar * ((k₀ : ℝ) + 1)) *
          expPartialSum Y μ θStar n ω := by
  intro n ω
  rw [expPartialSum_apply, hroot]
  dsimp [shiftedCapitalExponentialProcess, shiftedCapitalProcess]
  have hsplit :
      θStar * (partialSum Y n ω + ((k₀ : ℝ) + 1)) =
        θStar * ((k₀ : ℝ) + 1) + θStar * partialSum Y n ω := by
    ring
  rw [hsplit, Real.exp_add]
  simp

/-- Each stage of the shifted exponential process is measurable. -/
private theorem shiftedCapitalExponentialProcessMeasurable
    (hY_meas : ∀ n, Measurable (Y n)) {θStar : ℝ} {k₀ : ℕ} :
    ∀ n, Measurable (shiftedCapitalExponentialProcess Y θStar k₀ n) := by
  intro n
  have hExp : Measurable (fun x : ℝ ↦ Real.exp (θStar * x)) := by
    fun_prop
  -- Compose the shifted capital with the measurable exponential map.
  exact hExp.comp (shiftedCapitalProcessMeasurable (Y := Y) hY_meas (k₀ := k₀) n)

/-- The shifted exponential process is a martingale because it is a
constant multiple of `Z^{θ⋆}`. -/
private theorem shiftedCapitalExponentialProcess_martingale {θStar : ℝ} {k₀ : ℕ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θStar * Y 0 ω)) μ)
    (hθStar : θStar ∈ Set.Ioo (-δ) δ) (hroot : cgf (Y 0) μ θStar = 0) :
    Martingale (shiftedCapitalExponentialProcess Y θStar k₀) (Filtration.natural (partialSum Y)
      (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)) μ := by
  let ℱ := Filtration.natural (partialSum Y)
    (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  let c : ℝ := Real.exp (θStar * ((k₀ : ℝ) + 1))
  have hmart :
      Martingale (expPartialSum Y μ θStar) ℱ μ :=
    expPartialSum_martingale (Y := Y) (μ := μ) (hY_meas := hY_meas)
      (δ := δ) hY_indep hY_ident hY_exp_int hθStar
  have hshift :
      shiftedCapitalExponentialProcess Y θStar k₀ =
        c • expPartialSum Y μ θStar := by
    funext n ω
    simpa [c, Pi.smul_apply] using
      shiftedCapitalExponentialProcess_apply (Y := Y) (μ := μ) (k₀ := k₀) hroot n ω
  -- Rewrite the shifted process as a fixed scalar multiple of the base exponential martingale.
  rw [hshift]
  exact hmart.smul c

/-- The finite-horizon exact-hit event is measurable. -/
private theorem finiteShiftedHitEvent_measurable
    (hY_meas : ∀ n, Measurable (Y n)) {k₀ : ℕ} (N : ℕ) :
    MeasurableSet (finiteShiftedHitEvent Y k₀ N) := by
  induction N with
  | zero =>
      have hset :
          finiteShiftedHitEvent Y k₀ 0 = {ω | shiftedCapitalProcess Y k₀ 0 ω = 0} := by
        ext ω
        constructor
        · rintro ⟨n, hn, hhit⟩
          have hn_zero : n = 0 := Nat.eq_zero_of_le_zero hn
          simpa [hn_zero] using hhit
        · intro hhit
          exact ⟨0, le_rfl, hhit⟩
      rw [hset]
      -- At time `0`, the event is a single measurable preimage of `{0}`.
      change MeasurableSet ((shiftedCapitalProcess Y k₀ 0) ⁻¹' {0})
      exact
        (shiftedCapitalProcessMeasurable (Y := Y) hY_meas (k₀ := k₀) 0)
          (measurableSet_singleton 0)
  | succ N hN =>
      have hset :
          finiteShiftedHitEvent Y k₀ (N + 1) =
            finiteShiftedHitEvent Y k₀ N ∪
              {ω | shiftedCapitalProcess Y k₀ (N + 1) ω = 0} := by
        ext ω
        constructor
        · rintro ⟨n, hn, hhit⟩
          by_cases hle : n ≤ N
          · exact Or.inl ⟨n, hle, hhit⟩
          · have hn_last : n = N + 1 := by
              omega
            exact Or.inr (by simpa [hn_last] using hhit)
        · intro hω
          rcases hω with hω | hω
          · rcases hω with ⟨n, hn, hhit⟩
            exact ⟨n, Nat.le_trans hn (Nat.le_succ N), hhit⟩
          · exact ⟨N + 1, le_rfl, hω⟩
      rw [hset]
      -- Add the new final-time hit slice to the measurable finite-horizon union.
      exact hN.union <| by
        change MeasurableSet ((shiftedCapitalProcess Y k₀ (N + 1)) ⁻¹' {0})
        exact
          (shiftedCapitalProcessMeasurable (Y := Y) hY_meas (k₀ := k₀) (N + 1))
            (measurableSet_singleton 0)

/-- The shifted exponential process converges almost surely to `0`
because it is a constant multiple of `Z^{θ⋆}`. -/
private theorem shiftedCapitalExponentialProcess_tendsto_zero_ae {θStar : ℝ} {k₀ : ℕ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθStar : θStar ∈ Set.Ioo (-δ) δ) (hθStar_ne : θStar ≠ 0)
    (hroot : cgf (Y 0) μ θStar = 0) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n ↦ shiftedCapitalExponentialProcess Y θStar k₀ n ω) Filter.atTop (nhds 0) := by
  let c : ℝ := Real.exp (θStar * ((k₀ : ℝ) + 1))
  filter_upwards
      [expPartialSum_tendsto_zero_ae (Y := Y) (μ := μ) (δ := δ)
        hY_indep hY_ident hY_not_ae_const hY_exp_int hθStar hθStar_ne]
      with ω hω
  -- Transport the almost-sure decay through the constant-multiple identity for the shifted process.
  simpa [c, Pi.smul_apply, shiftedCapitalExponentialProcess_apply (Y := Y) (μ := μ) (k₀ := k₀)
    hroot] using hω.const_mul c

omit [MeasurableSpace Ω] in
/-- Stopping the shifted exponential process at the first hit of `0`
before time `N` splits into the hit contribution `1` and the no-hit terminal remainder. -/
private theorem stoppedShiftedCapitalExponential_repr {θStar : ℝ} {k₀ : ℕ} (N : ℕ) :
    let τN : Ω → ℕ := fun ω ↦ hittingBtwn (shiftedCapitalProcess Y k₀) ({0} : Set ℝ) 0 N ω
    stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
        (fun ω ↦ (τN ω : ℕ∞)) =
      fun ω ↦
        (finiteShiftedHitEvent Y k₀ N).indicator (fun _ ↦ (1 : ℝ)) ω +
          shiftedExponentialRemainder Y θStar k₀ N ω := by
  let τN : Ω → ℕ := fun ω ↦ hittingBtwn (shiftedCapitalProcess Y k₀) ({0} : Set ℝ) 0 N ω
  have hτN_eval :
      stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
        (fun ω ↦ (τN ω : ℕ∞)) =
          fun ω ↦ shiftedCapitalExponentialProcess Y θStar k₀ (τN ω) ω :=
    stoppedValue_coe_eq_eval (shiftedCapitalExponentialProcess Y θStar k₀) τN
  ext ω
  by_cases hhit : ω ∈ finiteShiftedHitEvent Y k₀ N
  · rcases hhit with ⟨j, hjN, hj0⟩
    have hhit_mem : ω ∈ finiteShiftedHitEvent Y k₀ N := ⟨j, hjN, hj0⟩
    have hhit_exists :
        ∃ i ∈ Set.Icc 0 N, shiftedCapitalProcess Y k₀ i ω ∈ ({0} : Set ℝ) := by
      refine ⟨j, ⟨Nat.zero_le j, hjN⟩, ?_⟩
      simpa [Set.mem_singleton_iff] using hj0
    have hcapital_zero : shiftedCapitalProcess Y k₀ (τN ω) ω = 0 := by
      -- On the hit slice, the bounded hitting time lands exactly on the level `0`.
      have h := stoppedValue_hittingBtwn_mem hhit_exists
      change stoppedValue (shiftedCapitalProcess Y k₀) (fun ξ ↦ (τN ξ : WithTop ℕ)) ω ∈
        ({0} : Set ℝ) at h
      have hEval : stoppedValue (shiftedCapitalProcess Y k₀)
          (fun ξ ↦ (τN ξ : WithTop ℕ)) ω = shiftedCapitalProcess Y k₀ (τN ω) ω :=
        congrFun (stoppedValue_coe_eq_eval (shiftedCapitalProcess Y k₀) τN) ω
      exact hEval.symm.trans (Set.mem_singleton_iff.mp h)
    have hτN_evalω :
        stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
            (fun ω ↦ (τN ω : ℕ∞)) ω =
          shiftedCapitalExponentialProcess Y θStar k₀ (τN ω) ω := by
      simpa using congrFun hτN_eval ω
    have hterm :
        stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
          (fun ω ↦ (τN ω : ℕ∞)) ω = 1 := by
      -- After rewriting the stopped value as evaluation, the exponential collapses at level `0`.
      calc
        stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
            (fun ω ↦ (τN ω : ℕ∞)) ω =
          shiftedCapitalExponentialProcess Y θStar k₀ (τN ω) ω := hτN_evalω
        _ = 1 := by
          dsimp [shiftedCapitalExponentialProcess]
          rw [hcapital_zero]
          simp
    simpa [hhit_mem, shiftedExponentialRemainder] using hterm
  · have hnohit :
      ¬ ∃ j ≤ N, shiftedCapitalProcess Y k₀ j ω = 0 := by
      simpa [finiteShiftedHitEvent] using hhit
    have hτN_eq : τN ω = N := by
      -- On the no-hit slice, the bounded hitting time never finds `0`, so it returns the endpoint.
      dsimp [τN]
      rw [hittingBtwn, ite_eq_right]
      intro hexists
      apply hnohit
      rcases hexists with ⟨j, hj, hj0⟩
      exact ⟨j, hj.2, by simpa [Set.mem_singleton_iff] using hj0⟩
    have hτN_evalω :
        stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
            (fun ω ↦ (τN ω : ℕ∞)) ω =
          shiftedCapitalExponentialProcess Y θStar k₀ (τN ω) ω := by
      simpa using congrFun hτN_eval ω
    have hterm :
        stoppedValue (shiftedCapitalExponentialProcess Y θStar k₀)
          (fun ω ↦ (τN ω : ℕ∞)) ω =
          shiftedCapitalExponentialProcess Y θStar k₀ N ω := by
      -- After the no-hit normalization, the stopped process is just the terminal stage `N`.
      simpa [hτN_eq] using hτN_evalω
    simpa [hhit, shiftedExponentialRemainder, hτN_eq] using hterm

/-- Optional stopping at the first hit of `0` before time `N`
expresses the bounded-horizon hit probability as the initial exponential capital minus the
no-hit remainder term. -/
private theorem finiteShiftedHitEvent_probability_eq_initial_sub_remainder {θStar : ℝ} {k₀ : ℕ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθStar : θStar ∈ Set.Ioo (-δ) δ) (hroot : cgf (Y 0) μ θStar = 0) (N : ℕ) :
    μ.real (finiteShiftedHitEvent Y k₀ N) =
      Real.exp (θStar * ((k₀ : ℝ) + 1)) -
        ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ := by
  let τN : Ω → ℕ := fun ω ↦ hittingBtwn (shiftedCapitalProcess Y k₀) ({0} : Set ℝ) 0 N ω
  let τs : Ω → ℕ∞ := fun ω ↦ (τN ω : ℕ∞)
  let A : Set Ω := finiteShiftedHitEvent Y k₀ N
  let X : ℕ → Ω → ℝ := shiftedCapitalExponentialProcess Y θStar k₀
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    Filtration.natural (partialSum Y)
      (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  have hA_meas : MeasurableSet A :=
    finiteShiftedHitEvent_measurable (Y := Y) (hY_meas := hY_meas) (k₀ := k₀) N
  have hX_mart : Martingale X ℱ μ := by
    simpa [ℱ, X] using
      shiftedCapitalExponentialProcess_martingale (Y := Y) (μ := μ) (hY_meas := hY_meas)
        (δ := δ) (k₀ := k₀) hY_indep hY_ident (hY_exp_int θStar hθStar) hθStar hroot
  have hX_adapted : Adapted ℱ (shiftedCapitalProcess Y k₀) :=
    shiftedCapitalProcessAdapted (k₀ := k₀) hY_meas
  have hτ : IsStoppingTime ℱ τs := by
    -- The bounded zero-hitting time is a stopping time because the shifted capital is adapted.
    intro i
    exact hX_adapted.isStoppingTime_hittingBtwn (n := 0) (n' := N)
      (measurableSet_singleton 0) i
  have hτ_le : ∀ ω, τs ω ≤ N := by
    intro ω
    have hω :
        hittingBtwn (shiftedCapitalProcess Y k₀) ({0} : Set ℝ) 0 N ω ≤ N :=
      hittingBtwn_le ω
    -- Convert the nat-valued bounded hitting time into the `ℕ∞` bound required by optional stopping.
    change ((τN ω : ℕ∞) ≤ (N : ℕ∞))
    exact_mod_cast hω
  have hexpected_stopped :
      ∫ ω, stoppedValue X τs ω ∂μ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
    calc
      ∫ ω, stoppedValue X τs ω ∂μ =
          ∫ ω, stoppedValue X (fun _ ↦ (0 : ℕ∞)) ω ∂μ := by
            exact martingale_expected_stoppedValue_eq_of_le_of_bounded
              (X := X) (μ := μ) (ℱ := ℱ) hX_mart (isStoppingTime_const ℱ 0) hτ
              (fun ω ↦ by simp [τs]) hτ_le
      _ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
        change ∫ ω, X 0 ω ∂μ = Real.exp (θStar * ((k₀ : ℝ) + 1))
        simp [X, shiftedCapitalExponentialProcess, shiftedCapitalProcess, partialSum]
  have hrepr_integral :
      ∫ ω, stoppedValue X τs ω ∂μ =
        μ.real A + ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ := by
    have hrepr :
        stoppedValue X τs =
          fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω +
            shiftedExponentialRemainder Y θStar k₀ N ω := by
      -- Rewrite the stopped value into the hit indicator plus the terminal no-hit remainder.
      simpa [A, X, τs, τN] using
        (stoppedShiftedCapitalExponential_repr (Y := Y) (θStar := θStar) (k₀ := k₀) N)
    calc
      ∫ ω, stoppedValue X τs ω ∂μ =
          ∫ ω,
            (A.indicator (fun _ ↦ (1 : ℝ)) ω +
              shiftedExponentialRemainder Y θStar k₀ N ω) ∂μ := by
            rw [hrepr]
      _ =
          ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ +
            ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ := by
              rw [integral_add]
              · exact (integrable_const (1 : ℝ)).indicator hA_meas
              · simpa [A, X, shiftedExponentialRemainder] using
                  (hX_mart.integrable N).indicator hA_meas.compl
      _ = μ.real A + ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ := by
        rw [integral_indicator_const (1 : ℝ) hA_meas]
        simp [A, smul_eq_mul]
  -- Compare the optional-stopping expectation with the explicit hit/no-hit decomposition.
  linarith [hexpected_stopped, hrepr_integral]

/-- If a nearest-neighbor path has not hit `0` by time `N`, then the
shifted capital at time `N` is at least `1`. -/
private theorem shiftedCapital_one_le_of_noFiniteHit {ω : Ω} {k₀ N : ℕ}
    (hω : ∀ n, Y n ω = -1 ∨ Y n ω = 1)
    (hnohit : ω ∉ finiteShiftedHitEvent Y k₀ N) :
    1 ≤ shiftedCapitalProcess Y k₀ N ω := by
  have hnonneg : 0 ≤ shiftedCapitalProcess Y k₀ N ω := by
    by_contra hneg
    have hruin : ∃ n ≤ N, partialSum Y n ω + (k₀ : ℝ) < 0 := by
      refine ⟨N, le_rfl, ?_⟩
      dsimp [shiftedCapitalProcess] at hneg
      linarith
    rcases
        (finiteRuin_iff_shiftedHitZero_of_twoPoint
          (Y := Y) (ω := ω) (k₀ := k₀) (N := N) hω).1 hruin with
      ⟨n, hn, hzero⟩
    exact hnohit ⟨n, hn, hzero⟩
  have hne_zero : shiftedCapitalProcess Y k₀ N ω ≠ 0 := by
    intro hzero
    exact hnohit ⟨N, le_rfl, hzero⟩
  rcases partialSum_integerValued_of_twoPoint (Y := Y) (ω := ω) hω N with ⟨z, hz⟩
  let m : ℤ := z + (k₀ + 1)
  have hm : shiftedCapitalProcess Y k₀ N ω = (m : ℝ) := by
    dsimp [shiftedCapitalProcess, m]
    rw [hz, Int.cast_add]
    norm_num
  have hm_nonneg : 0 ≤ m := by
    have hm_real : 0 ≤ (m : ℝ) := by
      simpa [hm] using hnonneg
    exact_mod_cast hm_real
  have hm_ne_zero : m ≠ 0 := by
    intro hm_zero
    apply hne_zero
    simpa [hm_zero] using hm
  have hm_pos : 1 ≤ m := by
    omega
  have hm_pos_real : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_pos
  simpa [hm] using hm_pos_real

/-- In the measurable nearest-neighbor setting, the no-hit remainder
integrals vanish by dominated convergence. -/
private theorem shiftedExponentialRemainder_tendsto_zero_of_measurable {θStar : ℝ} {k₀ : ℕ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0)
    (h_two_point : ∀ n, ∀ᵐ ω ∂μ, Y n ω = -1 ∨ Y n ω = 1)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c) :
    Filter.Tendsto
      (fun N ↦ ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ)
      Filter.atTop (nhds 0) := by
  have hθStar_neg : θStar < 0 :=
    cgf_root_neg_of_mean_pos (X := Y 0) (μ := μ) (δ := δ) hY_exp_int hY_mean_pos
      hθStar hroot hθStar_ne
  have hAllSigns : ∀ᵐ ω ∂μ, ∀ n, Y n ω = -1 ∨ Y n ω = 1 := by
    simpa using (ae_all_iff.2 h_two_point)
  have hF_meas :
      ∀ N, AEStronglyMeasurable (shiftedExponentialRemainder Y θStar k₀ N) μ := by
    intro N
    -- The remainder is the indicator of a measurable no-hit slice applied to a measurable stage.
    have hNoHit_meas : MeasurableSet (finiteShiftedHitEvent Y k₀ N)ᶜ :=
      (finiteShiftedHitEvent_measurable (Y := Y) (hY_meas := hY_meas) (k₀ := k₀) N).compl
    have hMeas : Measurable (shiftedExponentialRemainder Y θStar k₀ N) := by
      simpa [shiftedExponentialRemainder] using
        (shiftedCapitalExponentialProcessMeasurable (Y := Y) hY_meas (θStar := θStar)
          (k₀ := k₀) N).indicator hNoHit_meas
    exact hMeas.aestronglyMeasurable
  have hF_bound :
      ∀ N, ∀ᵐ ω ∂μ, ‖shiftedExponentialRemainder Y θStar k₀ N ω‖ ≤ 1 := by
    intro N
    filter_upwards [hAllSigns] with ω hω
    by_cases hhit : ω ∈ finiteShiftedHitEvent Y k₀ N
    · simp [shiftedExponentialRemainder, hhit]
    · have hcap :
          1 ≤ shiftedCapitalProcess Y k₀ N ω :=
        shiftedCapital_one_le_of_noFiniteHit (Y := Y) (ω := ω) (k₀ := k₀) (N := N) hω hhit
      have hexp_le :
          Real.exp (θStar * shiftedCapitalProcess Y k₀ N ω) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        nlinarith [hθStar_neg, hcap]
      have hnonneg :
          0 ≤ shiftedExponentialRemainder Y θStar k₀ N ω := by
        simp [shiftedExponentialRemainder, hhit, shiftedCapitalExponentialProcess]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      simpa [shiftedExponentialRemainder, hhit, shiftedCapitalExponentialProcess] using hexp_le
  have hF_tendsto :
      ∀ᵐ ω ∂μ, Filter.Tendsto
        (fun N ↦ shiftedExponentialRemainder Y θStar k₀ N ω) Filter.atTop (nhds 0) := by
    filter_upwards
        [hAllSigns,
          shiftedCapitalExponentialProcess_tendsto_zero_ae (Y := Y) (μ := μ) (δ := δ)
            (k₀ := k₀) hY_indep hY_ident hY_not_ae_const hY_exp_int hθStar hθStar_ne hroot]
        with ω hω hdecay
    by_cases hhit : ω ∈ shiftedHitEvent Y k₀
    · rcases hhit with ⟨M, hM⟩
      have hEventuallyZero :
          (fun N ↦ shiftedExponentialRemainder Y θStar k₀ N ω) =ᶠ[Filter.atTop] fun _ ↦ 0 := by
        refine Filter.eventually_atTop.2 ?_
        refine ⟨M, fun N hMN ↦ ?_⟩
        have hfinite : ω ∈ finiteShiftedHitEvent Y k₀ N := ⟨M, hMN, hM⟩
        simp [shiftedExponentialRemainder, hfinite]
      exact Filter.Tendsto.congr' hEventuallyZero.symm tendsto_const_nhds
    · have hNoFinite : ∀ N, ω ∉ finiteShiftedHitEvent Y k₀ N := by
        intro N hfinite
        rcases hfinite with ⟨n, hn, hzero⟩
        exact hhit ⟨n, hzero⟩
      have hEq :
          (fun N ↦ shiftedExponentialRemainder Y θStar k₀ N ω) =
            fun N ↦ shiftedCapitalExponentialProcess Y θStar k₀ N ω := by
        funext N
        simp [shiftedExponentialRemainder, hNoFinite N]
      exact Filter.Tendsto.congr' (Filter.EventuallyEq.of_eq hEq).symm hdecay
  simpa using
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ (1 : ℝ))
      hF_meas
      (integrable_const (1 : ℝ))
      hF_bound
      hF_tendsto

/-- In the measurable nearest-neighbor case, the bounded-horizon
stopping identity and the vanishing remainder assemble into the sharp ruin formula. -/
private theorem ruinProbability_eq_exp_cgf_root_of_two_point_steps_of_measurable {θStar : ℝ}
    {k₀ : ℕ} (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0)
    (h_two_point : ∀ n, ∀ᵐ ω ∂μ, Y n ω = -1 ∨ Y n ω = 1) :
    ruinProbability Y μ k₀ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
  have hY_exp_int :
      ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ := by
    intro ϑ hϑ
    have hExp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ := by
      exact
        (show Measurable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) by
          fun_prop).aestronglyMeasurable
    have hExp_bound :
        ∀ᵐ ω ∂μ, ‖Real.exp (ϑ * Y 0 ω)‖ ≤ max (Real.exp (-ϑ)) (Real.exp ϑ) := by
      filter_upwards [h_two_point 0] with ω hω
      rcases hω with hω | hω
      · simp [Real.norm_eq_abs, hω]
      · simp [Real.norm_eq_abs, hω]
    -- The `±1` support turns every exponential moment into a bounded measurable function.
    exact Integrable.mono' (integrable_const (max (Real.exp (-ϑ)) (Real.exp ϑ))) hExp_meas
      hExp_bound
  have hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c := by
    intro hconst
    rcases hconst with ⟨c, hc⟩
    have hmean_eq : μ[Y 0] = c := by
      calc
        μ[Y 0] = ∫ ω, c ∂μ := by
          simpa using integral_congr_ae hc
        _ = c := by
          simp
    have hcgf_const : cgf (Y 0) μ θStar = θStar * c :=
      (cgf_congr hc θStar).trans (cgf_const c)
    have hc_zero : c = 0 := by
      have hmul_zero : θStar * c = 0 := by
        linarith [hroot, hcgf_const]
      exact (mul_eq_zero.mp hmul_zero).resolve_left hθStar_ne
    linarith [hY_mean_pos, hmean_eq, hc_zero]
  have hHitEvent_eq_iUnion :
      shiftedHitEvent Y k₀ = ⋃ N, finiteShiftedHitEvent Y k₀ N := by
    ext ω
    constructor
    · rintro ⟨n, hzero⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨n, le_rfl, hzero⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨N, hN⟩
      rcases hN with ⟨n, hn, hzero⟩
      exact ⟨n, hzero⟩
  let A : ℕ → Set Ω := fun N ↦ finiteShiftedHitEvent Y k₀ N
  have hA_mono : Monotone A := by
    intro m n hmn ω hω
    rcases hω with ⟨j, hjm, hzero⟩
    exact ⟨j, Nat.le_trans hjm hmn, hzero⟩
  have hHit_finite : μ (shiftedHitEvent Y k₀) < ⊤ := by
    calc
      μ (shiftedHitEvent Y k₀) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = (1 : ENNReal) := by simp
      _ < ⊤ := by simp
  have hA_tendsto :
      Filter.Tendsto (fun N ↦ μ.real (A N)) Filter.atTop (nhds (μ.real (shiftedHitEvent Y k₀))) := by
    have hμ_tendsto : Filter.Tendsto (μ ∘ A) Filter.atTop (nhds (μ (⋃ N, A N))) :=
      tendsto_measure_iUnion_atTop hA_mono
    rw [← hHitEvent_eq_iUnion] at hμ_tendsto
    change Filter.Tendsto (fun N ↦ μ (A N)) Filter.atTop (nhds (μ (shiftedHitEvent Y k₀))) at hμ_tendsto
    rw [← ENNReal.tendsto_toReal_iff
      (fun N ↦ ne_top_of_le_ne_top hHit_finite.ne
        (measure_mono (show A N ⊆ shiftedHitEvent Y k₀ by
          intro ω hω
          rcases hω with ⟨n, hn, hzero⟩
          exact ⟨n, hzero⟩)))
      hHit_finite.ne] at hμ_tendsto
    simpa [A, Measure.real_def] using hμ_tendsto
  have hRemainder_tendsto :
      Filter.Tendsto
        (fun N ↦ ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ)
        Filter.atTop (nhds 0) :=
    shiftedExponentialRemainder_tendsto_zero_of_measurable (Y := Y) (μ := μ) (δ := δ) hY_meas
      hY_indep hY_ident hY_mean_pos hθStar hroot hθStar_ne h_two_point hY_exp_int
      hY_not_ae_const
  have hA_formula_tendsto :
      Filter.Tendsto (fun N ↦ μ.real (A N)) Filter.atTop
        (nhds (Real.exp (θStar * ((k₀ : ℝ) + 1)))) := by
    have hconst_sub :
        Filter.Tendsto
          (fun N ↦
            Real.exp (θStar * ((k₀ : ℝ) + 1)) -
              ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ)
          Filter.atTop
          (nhds (Real.exp (θStar * ((k₀ : ℝ) + 1)) - 0)) := by
      simpa using (tendsto_const_nhds.sub hRemainder_tendsto)
    have hA_formula :
        (fun N ↦ μ.real (A N)) =
          fun N ↦
            Real.exp (θStar * ((k₀ : ℝ) + 1)) -
              ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ := by
      funext N
      simpa [A] using
        finiteShiftedHitEvent_probability_eq_initial_sub_remainder
          (Y := Y) (μ := μ) (δ := δ) (k₀ := k₀) hY_meas hY_indep hY_ident hY_exp_int
          hθStar hroot N
    -- Compare the finite-horizon hit probabilities with the stopped exponential identity.
    rw [hA_formula]
    simpa using hconst_sub
  have hHit_real :
      μ.real (shiftedHitEvent Y k₀) = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
    exact tendsto_nhds_unique hA_tendsto hA_formula_tendsto
  have hAllSigns : ∀ᵐ ω ∂μ, ∀ n, Y n ω = -1 ∨ Y n ω = 1 := by
    simpa using (ae_all_iff.2 h_two_point)
  have hRuin_eq :
      {ω | ∃ n : ℕ, partialSum Y n ω + (k₀ : ℝ) < 0} =ᵐ[μ] shiftedHitEvent Y k₀ := by
    filter_upwards [hAllSigns] with ω hω
    apply propext
    constructor
    · rintro ⟨n, hruin⟩
      rcases
          (finiteRuin_iff_shiftedHitZero_of_twoPoint
            (Y := Y) (ω := ω) (k₀ := k₀) (N := n) hω).1 ⟨n, le_rfl, hruin⟩ with
        ⟨m, hm, hzero⟩
      exact ⟨m, hzero⟩
    · rintro ⟨n, hzero⟩
      refine ⟨n, ?_⟩
      dsimp [shiftedCapitalProcess] at hzero
      linarith
  calc
    ruinProbability Y μ k₀ = μ.real {ω | ∃ n : ℕ, partialSum Y n ω + (k₀ : ℝ) < 0} := by
      rfl
    _ = μ.real (shiftedHitEvent Y k₀) := measureReal_congr hRuin_eq
    _ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := hHit_real

/-- The no-hit remainder term tends to `0` because it is dominated by
`1` and agrees eventually either with `0` or with the shifted exponential process. -/
private theorem shiftedExponentialRemainder_tendsto_zero {θStar : ℝ} {k₀ : ℕ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0)
    (h_two_point : ∀ n, ∀ᵐ ω ∂μ, Y n ω = -1 ∨ Y n ω = 1)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c) :
    Filter.Tendsto
      (fun N ↦ ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ)
      Filter.atTop (nhds 0) := by
  let Ym : ℕ → Ω → ℝ := fun n ↦ (hY_ident n).aemeasurable_fst.mk (Y n)
  have hYm_eq : ∀ n, Y n =ᵐ[μ] Ym n := by
    intro n
    simpa [Ym] using (hY_ident n).aemeasurable_fst.ae_eq_mk
  have hYm_meas : ∀ n, Measurable (Ym n) := by
    intro n
    simpa [Ym] using (hY_ident n).aemeasurable_fst.measurable_mk
  have hYm_indep : iIndepFun Ym μ := by
    exact hY_indep.congr hYm_eq
  have hYm_ident : ∀ n, IdentDistrib (Ym n) (Ym 0) μ μ := by
    intro n
    have hYnYm : IdentDistrib (Y n) (Ym n) μ μ := by
      simpa [Ym] using ((hY_ident n).aemeasurable_fst).identDistrib_mk
    have hY0Ym0 : IdentDistrib (Y 0) (Ym 0) μ μ := by
      simpa [Ym] using ((hY_ident 0).aemeasurable_fst).identDistrib_mk
    exact hYnYm.symm.trans ((hY_ident n).trans hY0Ym0)
  have hYm_exp_int :
      ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Ym 0 ω)) μ := by
    intro ϑ hϑ
    refine (hY_exp_int ϑ hϑ).congr ?_
    filter_upwards [hYm_eq 0] with ω hω
    simp [hω]
  have hYm_not_ae_const : ¬ ∃ c : ℝ, Ym 0 =ᵐ[μ] fun _ ↦ c := by
    intro hconst
    rcases hconst with ⟨c, hc⟩
    exact hY_not_ae_const ⟨c, (hYm_eq 0).trans hc⟩
  have hYm_mean_pos : 0 < μ[Ym 0] := by
    -- The measurable modification does not change the first increment's expectation.
    rwa [← integral_congr_ae (hYm_eq 0)]
  have hYm_root : cgf (Ym 0) μ θStar = 0 := by
    -- The cgf root is invariant under the a.e. measurable replacement.
    exact (cgf_congr (μ := μ) (hYm_eq 0) θStar).symm.trans hroot
  have hYm_two_point : ∀ n, ∀ᵐ ω ∂μ, Ym n ω = -1 ∨ Ym n ω = 1 := by
    -- The `±1` support condition also transports along the measurable modification.
    exact twoPoint_ae_of_ae_eq (μ := μ) hYm_eq h_two_point
  have hpartial_ae :
      ∀ᵐ ω ∂μ, ∀ n, partialSum Y n ω = partialSum Ym n ω :=
    partialSum_ae_eq_of_incrementModification (μ := μ) hYm_eq
  have hRemainder_eq :
      ∀ N, shiftedExponentialRemainder Y θStar k₀ N =ᵐ[μ]
        shiftedExponentialRemainder Ym θStar k₀ N := by
    intro N
    filter_upwards [hpartial_ae] with ω hω
    have hfinite_eq :
        ω ∈ finiteShiftedHitEvent Y k₀ N ↔ ω ∈ finiteShiftedHitEvent Ym k₀ N := by
      constructor
      · rintro ⟨n, hn, hzero⟩
        refine ⟨n, hn, ?_⟩
        simpa [shiftedCapitalProcess, hω n] using hzero
      · rintro ⟨n, hn, hzero⟩
        refine ⟨n, hn, ?_⟩
        simpa [shiftedCapitalProcess, hω n] using hzero
    by_cases hhit : ω ∈ finiteShiftedHitEvent Y k₀ N
    · have hhitYm : ω ∈ finiteShiftedHitEvent Ym k₀ N := hfinite_eq.mp hhit
      simp [shiftedExponentialRemainder, hhit, hhitYm]
    · have hhitYm : ω ∉ finiteShiftedHitEvent Ym k₀ N := by
        intro hmem
        exact hhit (hfinite_eq.mpr hmem)
      simp [shiftedExponentialRemainder, hhit, hhitYm, shiftedCapitalExponentialProcess,
        shiftedCapitalProcess, hω N]
  have hIntegral_eq :
      (fun N ↦ ∫ ω, shiftedExponentialRemainder Y θStar k₀ N ω ∂μ) =
        fun N ↦ ∫ ω, shiftedExponentialRemainder Ym θStar k₀ N ω ∂μ := by
    funext N
    exact integral_congr_ae (hRemainder_eq N)
  rw [hIntegral_eq]
  exact
    shiftedExponentialRemainder_tendsto_zero_of_measurable (Y := Ym) (μ := μ) (δ := δ)
      (k₀ := k₀) hYm_meas hYm_indep hYm_ident hYm_mean_pos hθStar hYm_root hθStar_ne
      hYm_two_point hYm_exp_int hYm_not_ae_const

/-- Choose the measurable representative of each increment provided by
the identical-distribution witness with the reference increment `Y 0`. -/
private def measurableIncrementRepresentative
    (Y : ℕ → Ω → ℝ) (μ : Measure Ω)
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) : ℕ → Ω → ℝ :=
  fun n ↦ (hY_ident n).aemeasurable_fst.mk (Y n)

omit [IsProbabilityMeasure μ] in
/-- The chosen measurable representative agrees almost everywhere with
the original increment process. -/
private theorem ae_eq_measurableIncrementRepresentative
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) :
    ∀ n, Y n =ᵐ[μ] measurableIncrementRepresentative Y μ hY_ident n := by
  intro n
  -- The measurable representative is obtained by modifying only on a null set.
  simpa [measurableIncrementRepresentative] using (hY_ident n).aemeasurable_fst.ae_eq_mk

omit [IsProbabilityMeasure μ] in
/-- The chosen representative process is genuinely measurable in each
coordinate. -/
private theorem measurable_measurableIncrementRepresentative
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) :
    ∀ n, Measurable (measurableIncrementRepresentative Y μ hY_ident n) := by
  intro n
  -- The representative is built from the measurable version attached to `IdentDistrib`.
  simpa [measurableIncrementRepresentative] using (hY_ident n).aemeasurable_fst.measurable_mk

omit [IsProbabilityMeasure μ] in
/-- Replacing each increment by the measurable representative keeps
the family identically distributed with the time-`0` representative. -/
private theorem identDistrib_measurableIncrementRepresentative
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) :
    ∀ n,
      IdentDistrib
        (measurableIncrementRepresentative Y μ hY_ident n)
        (measurableIncrementRepresentative Y μ hY_ident 0) μ μ := by
  intro n
  have hYnYm :
      IdentDistrib (Y n) (measurableIncrementRepresentative Y μ hY_ident n) μ μ := by
    -- Each representative is still identically distributed with the original increment.
    simpa [measurableIncrementRepresentative] using
      ((hY_ident n).aemeasurable_fst).identDistrib_mk
  have hY0Ym0 :
      IdentDistrib (Y 0) (measurableIncrementRepresentative Y μ hY_ident 0) μ μ := by
    -- Apply the same measurable-representative construction at the reference coordinate `0`.
    simpa [measurableIncrementRepresentative] using
      ((hY_ident 0).aemeasurable_fst).identDistrib_mk
  -- Compare both measurable representatives through the original identical-distribution chain.
  exact hYnYm.symm.trans ((hY_ident n).trans hY0Ym0)

/-- For i.i.d. increments taking values `±1` almost surely and having positive mean, the
strict-ruin probability from natural initial capital `k₀` is `exp (θStar * (k₀ + 1))`
at a nonzero cumulant-generating function root `θStar` in the indicated interval.
The shift by one accounts for crossing strictly below zero. -/
theorem ruinProbability_eq_exp_cgf_root_of_two_point_steps {θStar : ℝ} {k₀ : ℕ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_mean_pos : 0 < μ[Y 0]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf (Y 0) μ θStar = 0) (hθStar_ne : θStar ≠ 0)
    (h_two_point : ∀ n, ∀ᵐ ω ∂μ, Y n ω = -1 ∨ Y n ω = 1) :
    ruinProbability Y μ k₀ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
  let Ym : ℕ → Ω → ℝ := measurableIncrementRepresentative Y μ hY_ident
  have hYm_eq : ∀ n, Y n =ᵐ[μ] Ym n := by
    -- The measurable representative changes each increment only on a null set.
    simpa [Ym] using ae_eq_measurableIncrementRepresentative (Y := Y) (μ := μ) hY_ident
  have hYm_meas : ∀ n, Measurable (Ym n) := by
    -- The extracted helper packages measurability of the representative family.
    simpa [Ym] using measurable_measurableIncrementRepresentative (Y := Y) (μ := μ) hY_ident
  have hYm_indep : iIndepFun Ym μ := by
    exact hY_indep.congr hYm_eq
  have hYm_ident : ∀ n, IdentDistrib (Ym n) (Ym 0) μ μ := by
    -- The measurable replacement preserves the common increment law.
    simpa [Ym] using
      identDistrib_measurableIncrementRepresentative (Y := Y) (μ := μ) hY_ident
  have hYm_mean_pos : 0 < μ[Ym 0] := by
    -- The measurable modification leaves the first-step expectation unchanged.
    rwa [← integral_congr_ae (hYm_eq 0)]
  have hYm_root : cgf (Ym 0) μ θStar = 0 := by
    -- The cgf root survives passage to the measurable representative.
    exact (cgf_congr (μ := μ) (hYm_eq 0) θStar).symm.trans hroot
  have hYm_two_point : ∀ n, ∀ᵐ ω ∂μ, Ym n ω = -1 ∨ Ym n ω = 1 := by
    -- The measurable representative still takes only the values `-1` and `1` almost surely.
    exact twoPoint_ae_of_ae_eq (μ := μ) hYm_eq h_two_point
  calc
    ruinProbability Y μ k₀ = ruinProbability Ym μ k₀ := by
      exact ruinProbability_congr (μ := μ) hYm_eq (k₀ := (k₀ : ℝ))
    _ = Real.exp (θStar * ((k₀ : ℝ) + 1)) := by
      exact
        ruinProbability_eq_exp_cgf_root_of_two_point_steps_of_measurable
          (Y := Ym) (μ := μ) (δ := δ) hYm_meas hYm_indep hYm_ident hYm_mean_pos hθStar
          hYm_root hθStar_ne hYm_two_point

end

end ProbabilityTheory
