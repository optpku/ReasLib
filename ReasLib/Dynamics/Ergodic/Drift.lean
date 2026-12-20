/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Dynamics.BirkhoffSum.Barrier
public import ReasLib.Dynamics.BirkhoffSum.Convergence
public import ReasLib.Dynamics.Ergodic.BirkhoffSum

import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Notation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.WLOG
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Positive drift of ergodic Birkhoff sums

For an integrable real observable in an ergodic probability-preserving system,
divergence of the orbit sums to positive infinity almost surely is equivalent to
divergence with positive probability and to almost-sure convergence of the
Birkhoff averages to the strictly positive integral of the observable.

The implication from divergence to a positive integral uses a positive-measure
barrier event. Its visit frequency gives a positive lower bound on the limiting
Birkhoff average.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory
open scoped Topology ProbabilityTheory

variable {Ω : Type*} {τ : Ω → Ω} {f : Ω → ℝ}

/-- A strictly positive limit of the Birkhoff averages forces the orbit partial sums to
tend to `+∞`. -/
private lemma tendsto_birkhoffSum_atTop_of_pos_average_limit {ω : Ω} {c : ℝ}
    (hc : 0 < c)
    (hω :
      Tendsto
        (fun n ↦ birkhoffAverage ℝ τ f n ω)
        atTop
        (𝓝 c)) :
    Tendsto
      (fun n ↦ birkhoffSum τ f n ω)
      atTop atTop := by
  have hc_half : 0 < c / 2 := by linarith
  have hω_shift :
      Tendsto
        (fun n ↦ birkhoffAverage ℝ τ f (n + 1) ω)
        atTop
        (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).2 hω
  have hEventually :
      ∀ᶠ n in atTop,
        c / 2 ≤ birkhoffAverage ℝ τ f (n + 1) ω := by
    have hnhds : Set.Ici (c / 2) ∈ 𝓝 c := Ici_mem_nhds <| by linarith
    exact hω_shift hnhds
  have hLower :
      (fun n ↦ (((n + 1 : ℕ) : ℝ) * (c / 2))) ≤ᶠ[atTop]
        (fun n ↦ birkhoffSum τ f (n + 1) ω) := by
    filter_upwards [hEventually] with n hn
    have hn0 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    calc
      (((n + 1 : ℕ) : ℝ) * (c / 2)) ≤
          ((n + 1 : ℕ) : ℝ) * birkhoffAverage ℝ τ f (n + 1) ω := by
            gcongr
      _ = birkhoffSum τ f (n + 1) ω := by
        rw [birkhoffAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hLinear :
      Tendsto (fun n ↦ (((n + 1 : ℕ) : ℝ) * (c / 2))) atTop atTop := by
    exact ((tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop).atTop_mul_const hc_half
  have hShift :
      Tendsto
        (fun n ↦ birkhoffSum τ f (n + 1) ω)
        atTop atTop :=
    tendsto_atTop_mono' atTop hLower hLinear
  exact (tendsto_add_atTop_iff_nat 1).1 hShift

variable [MeasurableSpace Ω]

/-- The real indicator of a measurable barrier event is integrable on a probability space. -/
private lemma integrable_birkhoffSumBarrierIndicator
    (P : Measure Ω) [IsProbabilityMeasure P] (hτ : Measurable τ)
    (hf : Measurable f) (k : ℕ) :
    Integrable ((birkhoffSumBarrierEvent τ f k).indicator (fun _ : Ω ↦ (1 : ℝ))) P := by
  -- on a probability space the indicator is bounded by the integrable constant `1`.
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_birkhoffSumBarrierEvent hτ hf k)

/-- Almost-sure divergence of the orbit partial sums for a measurable observable and a
measure-preserving map gives a barrier event of strictly positive probability. -/
private lemma exists_measure_birkhoffSumBarrierEvent_pos
    (P : Measure Ω) [IsProbabilityMeasure P] (hτ : MeasurePreserving τ P P)
    (hf : Measurable f)
    (hAe :
      ∀ᵐ ω ∂P,
        Tendsto
          (fun n ↦ birkhoffSum τ f n ω)
          atTop atTop) :
    ∃ k : ℕ, 0 < P (birkhoffSumBarrierEvent τ f k) := by
  let A : Set Ω := {ω |
    Tendsto
      (fun n ↦ birkhoffSum τ f n ω)
      atTop atTop}
  let E : ℕ × ℕ → Set Ω := fun p ↦ (τ^[p.1]) ⁻¹' birkhoffSumBarrierEvent τ f p.2
  have hcover : A ⊆ ⋃ p : ℕ × ℕ, E p := by
    intro ω hω
    rcases exists_iterate_mem_birkhoffSumBarrierEvent_of_tendsto_atTop hω with ⟨j, k, hjk⟩
    refine Set.mem_iUnion.mpr ⟨(j, k), ?_⟩
    exact hjk
  have hAae : A =ᵐ[P] Set.univ := by
    filter_upwards [hAe] with ω hω
    exact propext (iff_of_true hω (Set.mem_univ ω))
  have hAone : P A = 1 := (measure_congr hAae).trans (measure_univ : P Set.univ = 1)
  have hUnionPos : 0 < P (⋃ p : ℕ × ℕ, E p) := by
    calc
      0 < P A := by simp [hAone]
      _ ≤ P (⋃ p : ℕ × ℕ, E p) := measure_mono hcover
  obtain ⟨p, hp⟩ :
      ∃ p : ℕ × ℕ, 0 < P (E p) :=
    MeasureTheory.exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hUnionPos)
  refine ⟨p.2, ?_⟩
  have hpreimage :
      P (E p) = P (birkhoffSumBarrierEvent τ f p.2) := by
    simpa [E] using
      (hτ.iterate p.1).measure_preimage
        (measurableSet_birkhoffSumBarrierEvent hτ.measurable hf p.2).nullMeasurableSet
  rwa [hpreimage] at hp

private theorem ae_birkhoffSum_tendsto_atTop_congr
    {P : Measure Ω} {g : Ω → ℝ} (hτ : MeasurePreserving τ P P) (hfg : f =ᵐ[P] g) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffSum τ f n ω) atTop atTop ↔
      Tendsto (fun n ↦ birkhoffSum τ g n ω) atTop atTop := by
  have hS : ∀ᵐ ω ∂P, ∀ n, birkhoffSum τ f n ω = birkhoffSum τ g n ω :=
    ae_all_iff.2 (hτ.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hfg)
  exact hS.mono fun _ h ↦ tendsto_congr h

/-- For an ergodic self-map of a probability space, if the orbit partial sums of an
integrable real observable tend to `+∞` almost surely, its integral is strictly positive. -/
lemma Ergodic.integral_pos_of_birkhoffSum_tendsto_atTop_ae
    {P : Measure Ω} [IsProbabilityMeasure P] (hP : Ergodic τ P)
    (h_int : Integrable f P)
    (hAe :
      ∀ᵐ ω ∂P,
        Tendsto
          (fun n ↦ birkhoffSum τ f n ω)
          atTop atTop) :
    0 < P[f] := by
  -- Replace the observable by a measurable representative to form measurable barriers.
  wlog hf : Measurable f generalizing f with hPosOfMeasurable
  · let g := h_int.aemeasurable.mk f
    have hfg : f =ᵐ[P] g := h_int.aemeasurable.ae_eq_mk
    have hg_meas : Measurable g := h_int.aemeasurable.measurable_mk
    have hg_int : Integrable g P := h_int.congr hfg
    have hDiv := ae_birkhoffSum_tendsto_atTop_congr hP.toMeasurePreserving hfg
    have hAe_g : ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffSum τ g n ω) atTop atTop :=
      hAe.mp (hDiv.mono fun _ h ↦ h.mp)
    rw [integral_congr_ae hfg]
    exact hPosOfMeasurable (f := g) hg_int hAe_g hg_meas
  obtain ⟨k, hkPos⟩ := exists_measure_birkhoffSumBarrierEvent_pos P hP.toMeasurePreserving hf hAe
  let ε : ℝ := (1 : ℝ) / (k + 1)
  let g : Ω → ℝ := (birkhoffSumBarrierEvent τ f k).indicator (fun _ : Ω ↦ (1 : ℝ))
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hg_int : Integrable g P := by
    simpa [g] using integrable_birkhoffSumBarrierIndicator P hP.measurable hf k
  have hAverageEval :
      ∀ᵐ ω ∂P,
        Tendsto
          (fun n ↦ birkhoffAverage ℝ τ f n ω)
          atTop
          (𝓝 (P[f])) :=
    birkhoffAverage_tendsto_ae_expectation_of_ergodic
      (P := P) (τ := τ) (f := f) hP h_int
  have hAverageBarrier :
      ∀ᵐ ω ∂P,
        Tendsto
          (fun n ↦ birkhoffAverage ℝ τ g n ω)
          atTop
          (𝓝 (P[g])) :=
    birkhoffAverage_tendsto_ae_expectation_of_ergodic
      (P := P) (τ := τ) (f := g) hP hg_int
  have hgExpectation : P[g] = P.real (birkhoffSumBarrierEvent τ f k) := by
    -- the expectation of the barrier indicator is the real-valued probability of
    -- the barrier event.
    simpa only [g, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := P) (1 : ℝ)
        (measurableSet_birkhoffSumBarrierEvent hP.measurable hf k))
  have hgPos : 0 < P[g] := by
    rw [hgExpectation]
    exact ENNReal.toReal_pos (ne_of_gt hkPos) (measure_ne_top P _)
  have hLowerAe : ∀ᵐ ω ∂P, ε * P[g] ≤ P[f] := by
    filter_upwards [hAe, hAverageEval, hAverageBarrier] with ω hDiv hEval hBarrier
    let S : ℕ → ℝ := fun n ↦ birkhoffSum τ f n ω
    have hEventuallyNonneg : ∀ᶠ n in atTop, 0 ≤ S n := by
      simpa [S] using (tendsto_atTop.1 hDiv) (0 : ℝ)
    rcases Filter.mem_atTop_sets.mp hEventuallyNonneg with ⟨N, hN⟩
    obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) S
      ⟨0, by simp⟩
    have hLower :
        ∀ m : ℕ, S j ≤ S m := by
      intro m
      by_cases hm : m ≤ N
      · exact hjmin m <| by simp [hm]
      · have hj0 : S j ≤ S 0 := hjmin 0 <| by simp
        have hmNonneg : 0 ≤ S m := hN m (Nat.le_of_lt (Nat.lt_of_not_ge hm))
        have hjNonpos : S j ≤ 0 := by simpa [S] using hj0
        linarith
    have hBarrierShift :
        Tendsto
          (fun n ↦ birkhoffAverage ℝ τ g (n + 1) ω)
          atTop
          (𝓝 (P[g])) :=
      (tendsto_add_atTop_iff_nat 1).2 hBarrier
    have hDecay :
        Tendsto
          (fun n ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * S j))
          atTop
          (𝓝 (0 : ℝ)) := by
      have hInv :
          Tendsto
            (fun n ↦ (((n + 1 : ℕ) : ℝ)⁻¹))
            atTop
            (𝓝 (0 : ℝ)) := by
        exact (((tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
      simpa using hInv.mul tendsto_const_nhds
    have hScaledBarrier :
        Tendsto
          (fun n ↦ ε * birkhoffAverage ℝ τ g (n + 1) ω)
          atTop
          (𝓝 (ε * P[g])) := by
      simpa [ε] using tendsto_const_nhds.mul hBarrierShift
    have hEvalShift :
        Tendsto
          (fun n ↦ birkhoffAverage ℝ τ f (n + 1) ω)
          atTop
          (𝓝 (P[f])) :=
      (tendsto_add_atTop_iff_nat 1).2 hEval
    have hLeft :
        Tendsto
          (fun n ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * S j) +
            ε * birkhoffAverage ℝ τ g (n + 1) ω)
          atTop
          (𝓝 (ε * P[g])) := by
      simpa using hDecay.add hScaledBarrier
    -- compare the two convergent shifted averages through the pointwise lower bound
    -- supplied by the barrier-visit estimate.
    exact le_of_tendsto_of_tendsto' hLeft hEvalShift fun n ↦
      barrierAverage_le_birkhoffAverage
        (ω := ω) (L := S j) (k := k) (n := n) (by simpa [S] using hLower)
  exact (mul_pos hεpos hgPos).trans_le (eventually_const.mp hLowerAe)

/-- For an ergodic self-map of a probability space and an integrable real observable, the
following are equivalent: its orbit partial sums tend to `+∞` almost surely, the divergence
event has positive probability, and the Birkhoff averages converge almost surely to the
strictly positive integral of the observable. -/
theorem Ergodic.birkhoffSum_tendsto_atTop_tfae
    (P : Measure Ω) [IsProbabilityMeasure P] (hP : Ergodic τ P)
    (hf : Integrable f P) :
    List.TFAE
      [ ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffSum τ f n ω) atTop atTop
      , 0 < P {ω | Tendsto (fun n ↦ birkhoffSum τ f n ω) atTop atTop}
      , 0 < P[f] ∧
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ τ f n ω) atTop (𝓝 (P[f]))
      ] := by
  tfae_have 1 ↔ 2 := by
    let g := hf.aemeasurable.mk f
    have hfg : f =ᵐ[P] g := hf.aemeasurable.ae_eq_mk
    have hDiv := ae_birkhoffSum_tendsto_atTop_congr hP.toMeasurePreserving hfg
    have hMeasure :
        P {ω | Tendsto (fun n ↦ birkhoffSum τ f n ω) atTop atTop} =
          P {ω | Tendsto (fun n ↦ birkhoffSum τ g n ω) atTop atTop} := by
      apply measure_congr
      exact hDiv.mono fun _ h ↦ propext h
    rw [hMeasure, ← orbit_partial_sum_tendsto_atTop_ae_iff_measure_pos_of_ergodic P hP
      hf.aemeasurable.measurable_mk]
    exact eventually_congr hDiv
  tfae_have 3 → 1 := by
    rintro ⟨hPos, hAverage⟩
    exact hAverage.mono fun _ h ↦ tendsto_birkhoffSum_atTop_of_pos_average_limit hPos h
  tfae_have 1 → 3 := by
    intro hAe
    exact ⟨hP.integral_pos_of_birkhoffSum_tendsto_atTop_ae hf hAe,
      birkhoffAverage_tendsto_ae_expectation_of_ergodic hP hf⟩
  tfae_finish
