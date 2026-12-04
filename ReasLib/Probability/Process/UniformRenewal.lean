/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Process.Renewal
public import ReasLib.Probability.Independence.IID
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReasLib.Probability.Distributions.IrwinHall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Renewal counts with uniform interarrival times

For independent interarrival times uniformly distributed on `[0, 1]`, the
expected number of renewals by time `t` is the sum of the probabilities that
each successive arrival has occurred by `t`. The arrival times have Irwin–Hall
laws. Summing their distribution functions yields a finite alternating
exponential sum indexed by the integers from zero through `⌊t⌋`, minus one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The unit-interval measure assigns zero mass to `(-∞, 0]`. -/
private theorem unitIntervalVolume_Iic_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic (0 : ℝ)) = 0 := by
  -- Proof comment: restricting Lebesgue measure to `[0,1]` turns `(-∞, 0]` into the singleton
  -- `{0}`, and singletons have zero volume.
  rw [Measure.restrict_apply measurableSet_Iic]
  have hset : Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = ({0} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hx_nonpos, hx_unit⟩
      have hx_nonpos' : x ≤ 0 := by
        simpa using hx_nonpos
      apply Set.mem_singleton_iff.2
      exact le_antisymm hx_nonpos' hx_unit.1
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      simp
  rw [hset]
  simp

/-- The unit-interval measure gives the right half-interval mass
`1 / 2`. -/
private theorem unitIntervalVolume_real_Ioi_half :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi (1 / 2 : ℝ)) = (1 : ℝ) / 2 := by
  -- Proof comment: intersecting `(1 / 2, ∞)` with `[0,1]` leaves the interval `(1 / 2, 1]`,
  -- whose Lebesgue measure is `1 / 2`.
  rw [measureReal_def]
  rw [Measure.restrict_apply measurableSet_Ioi]
  have hset :
      Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hx_half, hx_unit⟩
      have hx_half' : (1 / 2 : ℝ) < x := by
        simpa using hx_half
      exact ⟨hx_half', hx_unit.2⟩
    · intro hx
      rcases hx with ⟨hx_half, hx_one⟩
      exact ⟨hx_half, ⟨by linarith, hx_one⟩⟩
  rw [hset]
  norm_num [Real.volume_Ioc]

/-- Every coordinate of an i.i.d. unit-interval interarrival sequence
has the same uniform law as the distinguished coordinate `X 0`. -/
private theorem interarrival_hasLaw_of_iid_unitInterval
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (n : ℕ) :
    HasLaw (X n) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  -- Proof comment: identical distribution transports the unit-interval law from `X 0` to `X n`.
  exact (hX_iid.identDistrib 0 n).hasLaw hX0_law

/-- Every finite prefix of the i.i.d. interarrival sequence has the
finite product of unit-interval laws as its distribution. -/
private theorem iid_unitInterval_prefix_hasLaw_pi
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (n : ℕ) :
    HasLaw (fun ω ↦ fun i : Fin n ↦ X i ω)
      (Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) P := by
  have hPrefix : iIndepFun (fun i : Fin n ↦ X i) P :=
    hX_iid.iIndepFun.precomp Fin.val_injective
  exact hPrefix.hasLaw_pi fun i ↦ interarrival_hasLaw_of_iid_unitInterval P X hX_iid hX0_law i

/-- Every interarrival is almost surely strictly positive under the
unit-interval law. -/
private theorem ae_interarrival_pos_of_iid_unitInterval
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < X n ω := by
  have h_pos_unitInterval : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 < x := by
    -- Proof comment: the uniform law on `[0,1]` assigns zero mass to the single point `0`.
    rw [ae_iff]
    simpa only [not_lt, Set.Iic] using unitIntervalVolume_Iic_zero
  refine ae_all_iff.2 fun n ↦ ?_
  have hXn_law := interarrival_hasLaw_of_iid_unitInterval P X hX_iid hX0_law n
  -- Proof comment: transport the positivity event through the law of `X n`.
  exact (hXn_law.ae_iff (measurable_const.lt measurable_id)).2 h_pos_unitInterval

/-- An i.i.d. unit-interval interarrival sequence almost surely has
strictly increasing arrival times and arrival times diverging to `∞`. -/
private theorem ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P,
      StrictMono (fun n ↦ arrivalTime X n ω) ∧
        Tendsto (fun n ↦ arrivalTime X n ω) atTop atTop := by
  let F : ℝ → ℝ := Set.indicator (Set.Ioi (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ))
  let Y : ℕ → Ω → ℝ := fun n ω ↦ F (X n ω)
  have hF_meas : Measurable F := by
    -- Proof comment: the large-gap indicator is measurable because `Ioi (1 / 2)` is measurable.
    simpa [F] using (measurable_indicator_const_iff (1 : ℝ)).2 measurableSet_Ioi
  have hF_law : HasLaw F (Measure.map F (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (show MeasurePreserving F _ _ from ⟨hF_meas, rfl⟩).hasLaw
  have hF_integrable : Integrable F (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hfinite : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (1 / 2 : ℝ)) ≠ ⊤ := by
      rw [Measure.restrict_apply measurableSet_Ioi]
      exact measure_ne_top_of_subset Set.inter_subset_right (by simp [Real.volume_Icc])
    exact (integrableOn_const (C := (1 : ℝ)) hfinite).integrable_indicator measurableSet_Ioi
  have hY_iIndep : iIndepFun Y P := by
    -- Proof comment: independence is preserved under measurable postcomposition.
    simpa only [Y, Function.comp_def] using hX_iid.iIndepFun.comp (fun _ ↦ F) (fun _ ↦ hF_meas)
  have hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) P P := by
    -- Proof comment: all large-gap indicators have the same law because the interarrivals are
    -- identically distributed.
    intro n
    simpa only [Y, Function.comp_def] using (hX_iid.identDistrib n 0).comp hF_meas
  have hY0_ident : IdentDistrib (Y 0) F P (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hY0_law : HasLaw (Y 0) (Measure.map F (volume.restrict (Set.Icc (0 : ℝ) 1))) P := by
      -- Proof comment: push the law of `X 0` forward through the indicator map `F`.
      simpa [Y] using hF_law.fun_comp hX0_law
    exact hY0_law.identDistrib hF_law
  have hY0_integrable : Integrable (Y 0) P := by
    -- Proof comment: integrability transfers across identical distribution.
    exact hY0_ident.integrable_iff.2 hF_integrable
  have hY0_expectation : P[Y 0] = (1 : ℝ) / 2 := by
    -- Proof comment: the mean of the indicator is exactly the half-interval probability.
    calc
      P[Y 0] = ∫ x, F x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        simpa [Y] using hX0_law.integral_comp hF_meas.aestronglyMeasurable
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi (1 / 2 : ℝ)) := by
        simp [F, integral_indicator_const, measurableSet_Ioi, smul_eq_mul]
      _ = (1 : ℝ) / 2 := unitIntervalVolume_real_Ioi_half
  have hY0_expectation_pos : 0 < P[Y 0] := by
    rw [hY0_expectation]
    norm_num
  have hY_limit :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i ω) / n) atTop
        (𝓝 (P[Y 0])) := by
    -- Proof comment: apply the strong law to the i.i.d. large-gap indicators.
    exact ProbabilityTheory.strong_law_ae_real Y hY0_integrable
      (fun i j hij ↦ hY_iIndep.indepFun hij) hY_ident
  have hX_pos : ∀ᵐ ω ∂P, ∀ n, 0 < X n ω :=
    ae_interarrival_pos_of_iid_unitInterval P X hX_iid hX0_law
  filter_upwards [hX_pos, hY_limit] with ω hX_pos_ω hY_limit_ω
  refine ⟨?_, ?_⟩
  · -- Proof comment: strictly positive interarrivals force strict growth of the arrival times.
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [arrivalTime_succ]
    exact lt_add_of_pos_right _ (hX_pos_ω n)
  · -- Route correction: instead of estimating the raw uniform sums directly, compare them with the
    -- count of interarrivals larger than `1 / 2`, whose strong-law limit is the positive constant
    -- `1 / 2`. Since `1_{x > 1 / 2} ≤ 2x` on `[0,1]`, this still yields a linear lower bound on
    -- the arrival times and hence divergence to `∞`.
    have hYsum_le_double_arrival :
        ∀ n, (∑ i ∈ Finset.range n, Y i ω) ≤ 2 * arrivalTime X n ω := by
      -- Proof comment: each large-gap indicator is bounded by twice the corresponding interarrival.
      intro n
      calc
        ∑ i ∈ Finset.range n, Y i ω ≤ ∑ i ∈ Finset.range n, 2 * X i ω := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          by_cases hlarge : 1 / 2 < X i ω
          · have hbound : (1 : ℝ) ≤ 2 * X i ω := by
              linarith
            have hlarge' : (2 : ℝ)⁻¹ < X i ω := by
              simpa using hlarge
            simpa [Y, F, hlarge'] using hbound
          · have hnonneg : 0 ≤ X i ω := (hX_pos_ω i).le
            have hbound : 0 ≤ 2 * X i ω := by
              exact mul_nonneg zero_le_two hnonneg
            have hlarge' : ¬ (2 : ℝ)⁻¹ < X i ω := by
              simpa using hlarge
            simpa [Y, F, hlarge'] using hbound
        _ = 2 * arrivalTime X n ω := by
          simp [arrivalTime, Finset.mul_sum]
    have hhalf_pos : 0 < P[Y 0] / 2 := by
      linarith
    have hhalf_lt : P[Y 0] / 2 < P[Y 0] := by
      linarith
    have havg_eventually :
        ∀ᶠ n : ℕ in atTop, P[Y 0] / 2 < (∑ i ∈ Finset.range n, Y i ω) / n := by
      -- Proof comment: the strong-law limit is positive, so the empirical frequency is
      -- eventually bounded below by half of that limit.
      exact hY_limit_ω.eventually (Ioi_mem_nhds hhalf_lt)
    have hlinear_le_sumY :
        (fun n : ℕ ↦ (P[Y 0] / 2) * (n : ℝ)) ≤ᶠ[atTop] fun n ↦ ∑ i ∈ Finset.range n, Y i ω := by
      -- Proof comment: multiply the eventual lower bound on the empirical frequencies by `n`.
      filter_upwards [havg_eventually] with n hn
      by_cases hzero : n = 0
      · subst hzero
        simp
      · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
        exact le_of_lt ((lt_div_iff₀ hn_pos).mp hn)
    have hquarter_pos : 0 < P[Y 0] / 4 := by
      linarith
    have hlinear_tendsto :
        Tendsto (fun n : ℕ ↦ (P[Y 0] / 4) * (n : ℝ)) atTop atTop := by
      -- Proof comment: a positive multiple of `n` still tends to `∞`.
      exact Filter.Tendsto.const_mul_atTop' hquarter_pos tendsto_natCast_atTop_atTop
    have harrival_lower :
        (fun n : ℕ ↦ (P[Y 0] / 4) * (n : ℝ)) ≤ᶠ[atTop] fun n ↦ arrivalTime X n ω := by
      filter_upwards [hlinear_le_sumY] with n hn
      have hdouble_le : (P[Y 0] / 2) * (n : ℝ) ≤ 2 * arrivalTime X n ω := by
        exact le_trans hn (hYsum_le_double_arrival n)
      linarith
    -- Proof comment: eventual domination by a divergent linear function forces the arrival times
    -- themselves to diverge to `∞`.
    exact tendsto_atTop_mono' atTop harrival_lower hlinear_tendsto

/-- An i.i.d. unit-interval interarrival sequence almost surely has
strictly increasing arrival times. -/
private theorem ae_arrivalTime_strictMono_of_iid_unitInterval
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, StrictMono (fun n ↦ arrivalTime X n ω) := by
  filter_upwards
    [ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval P X hX_iid hX0_law]
    with ω hω
  exact hω.1

/-- An i.i.d. unit-interval interarrival sequence almost surely has
arrival times diverging to `∞`. -/
private theorem ae_arrivalTime_tendsto_of_iid_unitInterval
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrivalTime X n ω) atTop atTop := by
  filter_upwards
    [ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval P X hX_iid hX0_law]
    with ω hω
  exact hω.2

/-- The pointwise tail-indicator expansion holds almost surely for i.i.d.
unit-interval interarrivals. -/
private theorem ae_renewalCount_eq_tsum_arrivalIndicators
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (t : NNReal) :
    ∀ᵐ ω ∂P,
      (renewalCount X t ω : ℝ) =
        ∑' n : ℕ, if arrivalTime X (n + 1) ω ≤ t then (1 : ℝ) else 0 := by
  filter_upwards
    [ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval P X hX_iid hX0_law]
    with ω hω
  exact renewalCount_eq_tsum_arrivalIndicators X hω.1 hω.2

/-- Every arrival time is almost everywhere measurable under the i.i.d.
unit-interval law assumptions. -/
private theorem arrivalTime_aemeasurable_of_iid_unitInterval
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ arrivalTime X n ω) P := by
  induction n with
  | zero =>
      -- Proof comment: the zeroth arrival time is the constant zero function.
      simp [arrivalTime_zero]
  | succ n ih =>
      -- Proof comment: `T_(n+1) = T_n + X_n`, so a.e.-measurability is preserved by addition.
      change AEMeasurable (arrivalTime X (n + 1)) P
      rw [arrivalTime_succ]
      exact ih.add (interarrival_hasLaw_of_iid_unitInterval P X hX_iid hX0_law n).aemeasurable

/-- The `(n + 1)`st arrival time has the same law as the sum of the
first `n + 1` coordinates on the finite unit cube with product measure. -/
private theorem arrivalTime_hasLaw_of_iid_unitInterval_prefixSum
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (n : ℕ) :
    HasLaw (fun ω ↦ arrivalTime X (n + 1) ω)
      (Measure.map (fun z : Fin (n + 1) → ℝ ↦ ∑ i, z i)
        (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))) P := by
  let prefixSum : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ ∑ i, z i
  have hSumMeas : Measurable prefixSum :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hPrefixLaw := iid_unitInterval_prefix_hasLaw_pi P X hX_iid hX0_law (n + 1)
  have hPrefixSumLaw :
      HasLaw prefixSum
        (Measure.map prefixSum (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))))
        (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    -- Proof comment: every measurable function has its pushforward law under the source measure.
    exact
      (show MeasurePreserving prefixSum
          (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))
          (Measure.map prefixSum (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))) from
        ⟨hSumMeas, rfl⟩).hasLaw
  -- Proof comment: compose the finite-prefix product-law with the measurable coordinate-sum map.
  convert hPrefixSumLaw.fun_comp hPrefixLaw using 1
  funext ω
  simpa [prefixSum, arrivalTime] using
    (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) (n + 1)).symm

/-- Each arrival-time event `T_(n+1) ≤ t` transports to the product-law
sublevel event for the coordinate sum on the finite unit cube. -/
private theorem arrivalTimeEvent_eq_prefixSumSublevel_of_iid_unitInterval
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    (t : NNReal) (n : ℕ) :
    P {ω | arrivalTime X (n + 1) ω ≤ t} =
      (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))
        {z | ∑ i, z i ≤ (t : ℝ)} := by
  let prefixSum : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ ∑ i, z i
  have hSumMeas : Measurable prefixSum :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hArrivalLaw :=
    arrivalTime_hasLaw_of_iid_unitInterval_prefixSum P X hX_iid hX0_law n
  calc
    P {ω | arrivalTime X (n + 1) ω ≤ t} =
        Measure.map (fun ω ↦ arrivalTime X (n + 1) ω) P (Set.Iic (t : ℝ)) := by
          -- Proof comment: rewrite the event through the pushforward law of the arrival time.
          symm
          rw [Measure.map_apply_of_aemeasurable
            (arrivalTime_aemeasurable_of_iid_unitInterval P X hX_iid hX0_law (n + 1))
            measurableSet_Iic]
          simp [Set.preimage, Set.mem_Iic]
    _ = Measure.map prefixSum (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))
          (Set.Iic (t : ℝ)) := by
            rw [hArrivalLaw.map_eq]
    _ = (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))
          {z | ∑ i, z i ≤ (t : ℝ)} := by
            -- Proof comment: apply the same pushforward rewrite on the finite-cube side.
            rw [Measure.map_apply_of_aemeasurable
              hSumMeas.aemeasurable measurableSet_Iic]
            rfl

/-- The nonnegative expectation of the renewal count is the tail sum of
the arrival-time probabilities. -/
private theorem renewalCountingProcess_lintegral_eq_tsum_arrivalTimeMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (t : NNReal) :
    (∫⁻ ω, (renewalCount X t ω : ENNReal) ∂P) =
      ∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t} := by
  exact lintegral_renewalCount_eq_tsum P X t
    (ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval P X hX_iid hX0_law)
    (fun n ↦ arrivalTime_aemeasurable_of_iid_unitInterval P X hX_iid hX0_law (n + 1))

/-- The fixed-`k` coefficient series coming from the Irwin--Hall tail
expansion collapses to a single exponential term, with the `k = 0` case contributing the
exceptional `-1`. -/
private theorem uniformArrivalTailCoefficient_tsum (k : ℕ) (a : ℝ) :
    (∑' n : ℕ, (Nat.choose (n + 1) k : ℝ) * a ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) =
      if k = 0 then Real.exp a - 1 else Real.exp a * a ^ k / (Nat.factorial k : ℝ) := by
  let g : ℕ → ℝ := fun n ↦ (Nat.choose n k : ℝ) * a ^ n / (Nat.factorial n : ℝ)
  have hterm_shift :
      ∀ n : ℕ,
        g (n + k) = (a ^ k / (Nat.factorial k : ℝ)) * (a ^ n / (Nat.factorial n : ℝ)) := by
    -- Proof comment: rewrite the shifted binomial coefficient by factorials so the whole tail is
    -- a constant multiple of the exponential series.
    intro n
    dsimp [g]
    have hchoose :
        (Nat.choose (n + k) k : ℝ) =
          (Nat.factorial (n + k) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial n : ℝ)) := by
      simpa [Nat.add_comm, mul_comm, mul_left_comm, mul_assoc] using
        (Nat.cast_add_choose (K := ℝ) (a := k) (b := n))
    have hkFactorial_ne_zero : (Nat.factorial k : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero k
    have hnFactorial_ne_zero : (Nat.factorial n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hnkFactorial_ne_zero : (Nat.factorial (n + k) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + k)
    rw [hchoose, pow_add, div_eq_mul_inv]
    field_simp [hkFactorial_ne_zero, hnFactorial_ne_zero, hnkFactorial_ne_zero]
  have hsBase : Summable (fun n : ℕ ↦ a ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial a
  have hs_shift : Summable (fun n : ℕ ↦ g (n + k)) := by
    -- Proof comment: the shifted coefficient family is a constant multiple of the exponential
    -- series, so it is summable.
    exact (hsBase.mul_left (a ^ k / (Nat.factorial k : ℝ))).congr
      (fun n ↦ (hterm_shift n).symm)
  have hs : Summable g := (summable_nat_add_iff k).1 hs_shift
  have hfull : (∑' n : ℕ, g n) = Real.exp a * a ^ k / (Nat.factorial k : ℝ) := by
    have hprefix_zero : ∑ i ∈ Finset.range k, g i = 0 := by
      -- Proof comment: the prefix terms vanish because `Nat.choose i k = 0` whenever `i < k`.
      refine Finset.sum_eq_zero ?_
      intro i hi
      dsimp [g]
      have hik : i < k := by
        simpa [Finset.mem_range] using hi
      have hchoose_zero : Nat.choose i k = 0 := Nat.choose_eq_zero_iff.mpr hik
      simp [hchoose_zero]
    calc
      ∑' n : ℕ, g n = ∑ i ∈ Finset.range k, g i + ∑' n : ℕ, g (n + k) := by
        -- Proof comment: split the full series into the zero prefix and the shifted tail.
        symm
        exact Summable.sum_add_tsum_nat_add k hs
      _ = ∑' n : ℕ, g (n + k) := by
        rw [hprefix_zero, zero_add]
      _ = ∑' n : ℕ, (a ^ k / (Nat.factorial k : ℝ)) * (a ^ n / (Nat.factorial n : ℝ)) := by
        refine tsum_congr fun n ↦ hterm_shift n
      _ = (a ^ k / (Nat.factorial k : ℝ)) * ∑' n : ℕ, (a ^ n / (Nat.factorial n : ℝ)) := by
        rw [tsum_mul_left]
      _ = Real.exp a * a ^ k / (Nat.factorial k : ℝ) := by
        have hexp :
            (∑' n : ℕ, a ^ n / (Nat.factorial n : ℝ)) = Real.exp a := by
          simpa [Real.exp_eq_exp_ℝ] using
            (congrArg (fun f : ℝ → ℝ => f a)
              (NormedSpace.exp_eq_tsum_div : NormedSpace.exp = fun x : ℝ =>
                ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ))).symm
        rw [hexp]
        ring
  have hzero : g 0 = if k = 0 then 1 else 0 := by
    -- Proof comment: removing the zeroth term creates exactly the exceptional `-1` in the
    -- `k = 0` case.
    by_cases hk : k = 0
    · subst hk
      simp [g]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      simp [g, hk, Nat.choose_eq_zero_of_lt hkpos]
  calc
    (∑' n : ℕ, (Nat.choose (n + 1) k : ℝ) * a ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) =
        ∑' n : ℕ, g (n + 1) := by
          simp [g]
    _ = ∑' n : ℕ, g n - g 0 := by
          -- Proof comment: rewrite the shifted series as the full series with its zeroth term
          -- removed.
          have hsplit := Summable.tsum_eq_zero_add hs
          rw [hsplit]
          ring
    _ = Real.exp a * a ^ k / (Nat.factorial k : ℝ) - (if k = 0 then 1 else 0) := by
          rw [hfull, hzero]
    _ = if k = 0 then Real.exp a - 1 else Real.exp a * a ^ k / (Nat.factorial k : ℝ) := by
          by_cases hk : k = 0
          · subst hk
            simp
          · simp [hk]

/-- The fixed-`k` Irwin--Hall coefficient series is summable, so finite
`k`-sums may be interchanged with the outer `tsum`. -/
private theorem uniformArrivalTailCoefficient_summable (k : ℕ) (a : ℝ) :
    Summable
      (fun n : ℕ ↦
        (Nat.choose (n + 1) k : ℝ) * a ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    -- Proof comment: the `k = 0` coefficients are just the exponential tail series.
    simpa using (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial a)
  · let f : ℕ → ℝ := fun n ↦ (Nat.choose n k : ℝ) * a ^ n / (Nat.factorial n : ℝ)
    have hsBase : Summable (fun n : ℕ ↦ a ^ n / (Nat.factorial n : ℝ)) :=
      Real.summable_pow_div_factorial a
    have hterm_shift :
        ∀ n : ℕ,
          f (n + k) = (a ^ k / (Nat.factorial k : ℝ)) * (a ^ n / (Nat.factorial n : ℝ)) := by
      intro n
      dsimp [f]
      have hchoose :
          (Nat.choose (n + k) k : ℝ) =
            (Nat.factorial (n + k) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial n : ℝ)) := by
        -- Proof comment: rewrite the shifted binomial coefficient by the factorial closed form.
        simpa [Nat.add_comm, mul_comm, mul_left_comm, mul_assoc] using
          (Nat.cast_add_choose (K := ℝ) (a := k) (b := n))
      have hkFactorial_ne_zero : (Nat.factorial k : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero k
      have hnFactorial_ne_zero : (Nat.factorial n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      have hnkFactorial_ne_zero : (Nat.factorial (n + k) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (n + k)
      rw [hchoose, pow_add, div_eq_mul_inv]
      field_simp [hkFactorial_ne_zero, hnFactorial_ne_zero, hnkFactorial_ne_zero]
    have hs_shift : Summable (fun n : ℕ ↦ f (n + k)) := by
      -- Proof comment: after shifting by `k`, the coefficients are a constant multiple of the
      -- exponential series, so the whole family is summable.
      exact (hsBase.mul_left (a ^ k / (Nat.factorial k : ℝ))).congr
        (fun n ↦ (hterm_shift n).symm)
    have hs : Summable f := (summable_nat_add_iff k).1 hs_shift
    -- Proof comment: the target coefficient family is the `1`-shift of the summable family `f`.
    simpa [f] using (summable_nat_add_iff 1).2 hs

/-- After the deterministic arrival-time probabilities are rewritten in
closed form, the remaining outer `tsum` collapses to the stated finite exponential sum. -/
private theorem uniformArrivalTailSeries_closedForm (t : NNReal) :
    (∑' n : ℕ,
      ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ)) =
      -1 + ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k /
          (Nat.factorial k : ℝ) := by
  let m : ℕ := Nat.floor (t : ℝ)
  let B : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k / (Nat.factorial k : ℝ)
  calc
    (∑' n : ℕ,
      ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ)) =
        ∑ k ∈ Finset.range (m + 1),
          ∑' n : ℕ,
            (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
              (Nat.factorial (n + 1) : ℝ) := by
          -- Proof comment: commute the finite `k`-sum with the outer `tsum`.
          simpa [m] using
            (Summable.tsum_finsetSum
              (s := Finset.range (m + 1))
              (f := fun k n : ℕ ↦
                (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
                  (Nat.factorial (n + 1) : ℝ))
              (fun k hk ↦
                by
                  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
                    (uniformArrivalTailCoefficient_summable k ((t : ℝ) - k)).mul_left
                      ((-1 : ℝ) ^ k)))
    _ = ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k *
            (∑' n : ℕ,
              (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
                (Nat.factorial (n + 1) : ℝ)) := by
          -- Proof comment: pull the constant sign factor out of each inner series.
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hmul :
              (∑' n : ℕ,
                (-1 : ℝ) ^ k *
                  ((Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
                    (Nat.factorial (n + 1) : ℝ))) =
                (-1 : ℝ) ^ k *
                  ∑' n : ℕ,
                    (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
                      (Nat.factorial (n + 1) : ℝ) := by
            rw [tsum_mul_left]
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
    _ = ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k *
            (if k = 0 then Real.exp ((t : ℝ) - k) - 1 else
              Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k / (Nat.factorial k : ℝ)) := by
          -- Proof comment: evaluate each fixed-`k` coefficient series explicitly.
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [uniformArrivalTailCoefficient_tsum]
    _ = ∑ k ∈ Finset.range m, B (k + 1) + (Real.exp (t : ℝ) - 1) := by
          -- Proof comment: separate the `k = 0` term, which is the only exceptional branch.
          simpa [m, B, Nat.succ_ne_zero, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
            (Finset.sum_range_succ'
              (fun k ↦
                (-1 : ℝ) ^ k *
                  (if k = 0 then Real.exp ((t : ℝ) - k) - 1 else
                    Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k /
                      (Nat.factorial k : ℝ)))
              m)
    _ = -1 + (∑ k ∈ Finset.range m, B (k + 1) + Real.exp (t : ℝ)) := by
          ring
    _ = -1 + ∑ k ∈ Finset.range (m + 1), B k := by
          rw [Finset.sum_range_succ']
          simp [B]
    _ = -1 + ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
          (-1 : ℝ) ^ k * Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k /
            (Nat.factorial k : ℝ) := by
          simp [m, B]

/-- Each arrival-time probability under the i.i.d. unit-interval law
has the finite Irwin--Hall closed form in `ℝ`. -/
private theorem arrivalTimeProbability_toReal_closedForm
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    (t : NNReal) (n : ℕ) :
    (P {ω | arrivalTime X (n + 1) ω ≤ t}).toReal =
      ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ) := by
  -- Proof comment: first rewrite the arrival-time event as a sublevel set for the finite prefix
  -- sum under the product unit-cube law, then apply the deterministic Irwin--Hall formula.
  rw [arrivalTimeEvent_eq_prefixSumSublevel_of_iid_unitInterval P X hX_iid hX0_law t n]
  exact measureReal_sum_le_uniformUnit (n + 1) t

/-- The real expectation of the renewal count is the `toReal` of the
`ENNReal` arrival-time tail sum already proved above. -/
private theorem renewalCountingProcess_expectation_eq_tsum_arrivalTimeMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) (t : NNReal) :
    P[fun ω ↦ (renewalCount X t ω : ℝ)] =
      (∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t}).toReal := by
  have hseries_aemeasurable :
      AEMeasurable
        (fun ω ↦
          ∑' n : ℕ,
            Set.indicator {ω' | arrivalTime X (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω) P := by
    -- Proof comment: each arrival-time indicator is a.e. measurable, so their `ENNReal` sum is
    -- a.e. measurable as well.
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    refine AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun n _ ↦ ?_
    refine aemeasurable_const.indicator₀ ?_
    exact nullMeasurableSet_le
      (arrivalTime_aemeasurable_of_iid_unitInterval P X hX_iid hX0_law (n + 1))
      aemeasurable_const
  have hrenewal_aemeasurable :
      AEMeasurable (fun ω ↦ (renewalCount X t ω : ENNReal)) P := by
    -- Proof comment: reuse the almost-sure indicator-series expansion to transfer
    -- a.e.-measurability to the renewal count.
    refine hseries_aemeasurable.congr ?_
    filter_upwards
      [ae_arrivalTime_strictMono_and_tendsto_of_iid_unitInterval P X hX_iid hX0_law]
      with ω hω
    exact (renewalCount_eq_tsum_arrivalIndicatorsENNReal X hω.1 hω.2).symm
  have hrenewal_finite :
      ∀ᵐ ω ∂P, (renewalCount X t ω : ENNReal) < ⊤ := by
    -- Proof comment: a natural-valued renewal count is automatically finite as an `ENNReal`.
    exact Filter.Eventually.of_forall fun ω ↦ ENNReal.natCast_lt_top _
  calc
    P[fun ω ↦ (renewalCount X t ω : ℝ)] =
        (∫⁻ ω, (renewalCount X t ω : ENNReal) ∂P).toReal := by
          -- Proof comment: convert the nonnegative real expectation to the matching `ENNReal`
          -- integral exactly once.
          simpa using
            (MeasureTheory.integral_toReal
              (μ := P)
              (f := fun ω ↦ (renewalCount X t ω : ENNReal))
              hrenewal_aemeasurable
              hrenewal_finite)
    _ = (∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t}).toReal := by
          rw [renewalCountingProcess_lintegral_eq_tsum_arrivalTimeMeasure P X hX_iid hX0_law t]

-- Use the tail-sum identity, identify the finite partial sums by the Irwin–Hall
-- law using inclusion-exclusion on the unit cube, and interchange the finite
-- coefficient sum with the infinite arrival tail.

/-- For i.i.d. interarrivals with uniform law on `[0,1]`, the expected renewal count
at nonnegative time `t` is minus one plus the alternating exponential sum over
integers from zero through `⌊t⌋`. -/
theorem renewalCount_mean_uniformUnit
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    (t : NNReal) :
    P[fun ω ↦ (renewalCount X t ω : ℝ)] =
      -1 + ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k / (Nat.factorial k : ℝ) :=
  by
  calc
    P[fun ω ↦ (renewalCount X t ω : ℝ)] =
        (∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t}).toReal := by
          -- Proof comment: start from the already-proved probabilistic tail-sum identity.
          simpa using
            renewalCountingProcess_expectation_eq_tsum_arrivalTimeMeasure P X hX_iid hX0_law t
    _ = ∑' n : ℕ, (P {ω | arrivalTime X (n + 1) ω ≤ t}).toReal := by
          -- Proof comment: event probabilities are finite under a probability measure, so `toReal`
          -- commutes with the outer `tsum`.
          rw [ENNReal.tsum_toReal_eq]
          intro n
          simp
    _ = ∑' n : ℕ,
          ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
            (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * ((t : ℝ) - k) ^ (n + 1) /
              (Nat.factorial (n + 1) : ℝ) := by
          -- Proof comment: rewrite each arrival-time probability in the deterministic
          -- Irwin--Hall normal form.
          refine tsum_congr ?_
          intro n
          rw [arrivalTimeProbability_toReal_closedForm P X hX_iid hX0_law t n]
    _ = -1 + ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
          (-1 : ℝ) ^ k * Real.exp ((t : ℝ) - k) * ((t : ℝ) - k) ^ k /
            (Nat.factorial k : ℝ) := uniformArrivalTailSeries_closedForm t

/-- For i.i.d. interarrivals with uniform law on `[0,1]`, the expected renewal count
at positive real time `T` is given by the alternating exponential formula in `T`. -/
theorem renewalCount_mean_uniformUnit_of_pos
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {T : ℝ} (hT : 0 < T) :
    P[fun ω ↦ (renewalCount X (Real.toNNReal T) ω : ℝ)] =
      -1 + ∑ k ∈ Finset.range (Nat.floor T + 1),
        (-1 : ℝ) ^ k * Real.exp (T - k) * (T - k) ^ k / (Nat.factorial k : ℝ) := by
  simpa [Real.toNNReal_of_nonneg hT.le] using
    renewalCount_mean_uniformUnit P X hX_iid hX0_law (Real.toNNReal T)

end ProbabilityTheory
