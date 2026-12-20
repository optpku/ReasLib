/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Series.WeightedExponential
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Independence.Measurable

import ReasLib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted exponential series of i.i.d. random variables

For an i.i.d. sequence of almost surely nonnegative random variables, fix
`0 < c < 1` and sum the terms `c^n * exp (X n)` over positive `n`. The
series is almost surely finite if the common law has finite mean, and
almost surely infinite otherwise. The proofs use tail probabilities to
control exceedances of linear thresholds via the Borel–Cantelli lemmas.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open MeasureTheory Filter Real
open scoped BigOperators ENNReal ProbabilityTheory Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

noncomputable section

namespace ProbabilityTheory

/-- The positive part of the scaled coordinate `x ↦ (2 / a) * x` is measurable. -/
private lemma measurable_scaledMax (a : ℝ) : Measurable fun x : ℝ ↦ max ((2 / a) * x) 0 := by
  -- Proof comment: the positive-part map is measurable, and scalar multiplication is measurable.
  fun_prop

/-- For `a > 0` and `t ≥ 0`, exceeding `t` with the positive part of `(2 / a) * x`
is equivalent to `x > (a / 2) * t`. -/
private lemma scaledMax_mem_Ioi_iff {a x t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    max ((2 / a) * x) 0 ∈ Set.Ioi t ↔ (a / 2) * t < x := by
  -- Proof comment: because `t ≥ 0`, the strict inequality against the `max` reduces to the
  -- scaled coordinate, and then positive scalar multiplication clears the factor `2 / a`.
  constructor
  · intro hx
    have hx_or : t < (2 / a) * x ∨ t < 0 := by
      simpa [Set.mem_Ioi, lt_max_iff] using hx
    rcases hx_or with hx' | hx'
    · have hmul : (a / 2) * t < (a / 2) * ((2 / a) * x) := by
        exact mul_lt_mul_of_pos_left hx' (show 0 < a / 2 by positivity)
      have hcancel : (a / 2) * ((2 / a) * x) = x := by
        field_simp [ha.ne']
      simpa [hcancel] using hmul
    · exact (not_lt_of_ge ht hx').elim
  · intro hx
    have hmul : (2 / a) * ((a / 2) * t) < (2 / a) * x := by
      exact mul_lt_mul_of_pos_left hx (show 0 < 2 / a by positivity)
    have hcancel : (2 / a) * ((a / 2) * t) = t := by
      field_simp [ha.ne']
    have hx' : t < (2 / a) * x := by
      simpa [hcancel] using hmul
    have hmax : t < max ((2 / a) * x) 0 := lt_of_lt_of_le hx' (le_max_left _ _)
    simpa [Set.mem_Ioi] using hmax

/-- A measurable, almost-everywhere nonnegative real random variable on a probability space
that is not integrable has a divergent sum of strict upper-tail probabilities at natural thresholds. -/
private lemma tsum_measure_Ioi_eq_top_of_not_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nonneg : 0 ≤ᵐ[P] Y) (hY_not_integrable : ¬ Integrable Y P) :
    (∑' n : ℕ, P {ω | (n : ℝ) < Y ω}) = ∞ := by
  -- Proof comment: if the tail-probability series were finite, the layer-cake estimate would force the
  -- nonnegative integral of `Y` to be finite, contradicting nonintegrability.
  by_contra hfinite
  have hsum_lt_top : (∑' n : ℕ, P {ω | (n : ℝ) < Y ω}) < ∞ := lt_top_iff_ne_top.mpr hfinite
  have hlintegral_lt_top :
      ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ∞ := by
    exact lt_of_le_of_lt
      (lintegral_le_tsum_measure_strict_superlevel_nat (μ := P) hY_meas hY_nonneg)
      hsum_lt_top
  have hY_integrable : Integrable Y P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hY_meas.aestronglyMeasurable hY_nonneg]
    exact hlintegral_lt_top.ne
  exact hY_not_integrable hY_integrable

/-- For a positive-index i.i.d. real family on a probability space, if its first coordinate is
almost surely nonnegative and integrable, then for each fixed `c ∈ (0, 1)` the weighted
exponential series is finite almost surely. -/
theorem ae_weightedExpSeries_lt_top_of_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_nonneg : 0 ≤ᵐ[P] X 1) (hX1_integrable : Integrable (X 1) P) :
    ∀ᵐ ω ∂P, weightedExpSeries X c ω < ∞ := by
  -- Proof comment: apply the first Borel-Cantelli lemma to the summable threshold events
  -- `{(a / 2) * n < X (n + 1)}` after transporting them to a single integrable coordinate.
  let a : ℝ := -Real.log (c : ℝ)
  let Z : Ω → ℝ := fun ω ↦ max ((2 / a) * X 1 ω) 0
  let A : ℕ → Set Ω := fun n ↦ (fun ω ↦ max ((2 / a) * X (n + 1) ω) 0) ⁻¹' Set.Ioi (n : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact neg_pos.mpr (Real.log_neg c.2.1 c.2.2)
  have hZ_integrable : Integrable Z P := by
    have hscaled : Integrable (fun ω ↦ (2 / a) * X 1 ω) P := hX1_integrable.const_mul (2 / a)
    have hZ_eq : Z =ᵐ[P] fun ω ↦ (2 / a) * X 1 ω := by
      filter_upwards [hX1_nonneg] with ω hω
      have hs : 0 ≤ (2 / a) * X 1 ω := by
        exact mul_nonneg (by positivity) hω
      simp [Z, hs]
    simpa using hscaled.congr hZ_eq.symm
  have hZ_nonneg : 0 ≤ Z := by
    intro ω
    exact le_max_right _ _
  have hZ_tsum :
      (∑' n : ℕ, P {ω | Z ω ∈ Set.Ioi (n : ℝ)}) < ∞ := by
    simpa [Z] using @ProbabilityTheory.tsum_prob_mem_Ioi_lt_top Ω ⟨P⟩ ‹IsProbabilityMeasure P›
      Z hZ_integrable hZ_nonneg
  have hZ_pre_tsum :
      (∑' n : ℕ, P ((fun ω ↦ max ((2 / a) * X 1 ω) 0) ⁻¹' Set.Ioi (n : ℝ))) < ∞ := by
    simpa [Set.preimage, Z, Set.mem_Ioi, lt_max_iff] using hZ_tsum
  have hA_tsum : (∑' n : ℕ, P (A n)) < ∞ := by
    calc
      (∑' n : ℕ, P (A n))
          = ∑' n : ℕ, P ((fun ω ↦ max ((2 / a) * X 1 ω) 0) ⁻¹' Set.Ioi (n : ℝ)) := by
              refine tsum_congr fun n ↦ ?_
              have hIdent :
                  IdentDistrib (fun ω ↦ max ((2 / a) * X (n + 1) ω) 0) Z P P := by
                simpa [Z, Function.comp_def] using (hX_iid.identDistrib n 0).comp (measurable_scaledMax a)
              simpa [A, Z] using hIdent.measure_mem_eq measurableSet_Ioi
      _ < ∞ := hZ_pre_tsum
  filter_upwards [MeasureTheory.ae_eventually_notMem hA_tsum.ne] with ω hω
  have hbound : ∀ᶠ n in atTop, X (n + 1) ω ≤ ((-Real.log (c : ℝ)) / 2) * n := by
    filter_upwards [hω] with n hn
    have hnot : ¬ (a / 2) * (n : ℝ) < X (n + 1) ω := by
      intro hlt
      exact hn ((scaledMax_mem_Ioi_iff ha (Nat.cast_nonneg n)).2 hlt)
    simpa [a] using le_of_not_gt hnot
  exact weightedExpSeries_lt_top_of_eventually_le X c hbound

/-- For a positive-index i.i.d. real family on a probability space, if its first coordinate is
almost surely nonnegative and not integrable, then for each fixed `c ∈ (0, 1)` the weighted
exponential series equals infinity almost surely. -/
theorem ae_weightedExpSeries_eq_top_of_not_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_nonneg : 0 ≤ᵐ[P] X 1) (hX1_not_integrable : ¬ Integrable (X 1) P) :
    ∀ᵐ ω ∂P, weightedExpSeries X c ω = ∞ := by
  -- Proof comment: replace the shifted i.i.d. family by measurable representatives, apply the
  -- second Borel-Cantelli lemma to the exceedance events `{a * n < Y n}`, and finally transport
  -- the shifted series back to `weightedExpSeries`.
  let a : ℝ := -Real.log (c : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact neg_pos.mpr (Real.log_neg c.2.1 c.2.2)
  rcases hX_iid.exists_measurable_version with ⟨Y, hY_meas, hY_ae, hY_iid⟩
  let W : Ω → ℝ := fun ω ↦ (1 / a) * Y 0 ω
  let B : ℕ → Set Ω := fun n ↦ {ω | a * n < Y n ω}
  have hY0_nonneg : 0 ≤ᵐ[P] Y 0 := by
    filter_upwards [hX1_nonneg, hY_ae 0] with ω hω hEq
    simpa [hEq] using hω
  have hW_meas : Measurable W := by
    dsimp [W]
    fun_prop
  have hW_nonneg : 0 ≤ᵐ[P] W := by
    have ha_inv : 0 ≤ 1 / a := by positivity
    filter_upwards [hY0_nonneg] with ω hω
    dsimp [W]
    exact mul_nonneg ha_inv hω
  have hW_not_integrable : ¬ Integrable W P := by
    intro hW_integrable
    have hY0_integrable : Integrable (Y 0) P := by
      simpa [W, mul_assoc, ha.ne'] using hW_integrable.const_mul a
    have hX1_integrable : Integrable (X 1) P := by
      simpa using hY0_integrable.congr (hY_ae 0)
    exact hX1_not_integrable hX1_integrable
  have hB_meas : ∀ n, MeasurableSet (B n) := by
    intro n
    simpa [B, Set.mem_Ioi, Set.preimage, Set.ofPred_mem_eq] using
      (hY_meas n) measurableSet_Ioi
  have hB_indep : iIndepSet B P := by
    simpa [B, Set.mem_Ioi, Set.preimage, Set.ofPred_mem_eq] using
      ProbabilityTheory.iIndepFun.iIndepSet_preimage P Y hY_meas hY_iid.iIndepFun
        (fun n ↦ Set.Ioi (a * n)) fun _ ↦ measurableSet_Ioi
  have hW_tail_eq_top : (∑' n : ℕ, P {ω | (n : ℝ) < W ω}) = ∞ :=
    tsum_measure_Ioi_eq_top_of_not_integrable P W hW_meas hW_nonneg hW_not_integrable
  have hB_tsum : (∑' n : ℕ, P (B n)) = ∞ := by
    calc
      (∑' n : ℕ, P (B n))
          = ∑' n : ℕ, P {ω | a * n < Y 0 ω} := by
              refine tsum_congr fun n ↦ ?_
              simpa [B, Set.mem_Ioi, Set.preimage] using
                (hY_iid.identDistrib n 0).measure_mem_eq measurableSet_Ioi
      _ = ∑' n : ℕ, P {ω | (n : ℝ) < W ω} := by
            refine tsum_congr fun n ↦ ?_
            congr 1
            ext ω
            constructor
            · intro hω
              have hω' : (1 / a) * (a * (n : ℝ)) < (1 / a) * Y 0 ω := by
                exact mul_lt_mul_of_pos_left hω (one_div_pos.mpr ha)
              simpa [W, mul_assoc, ha.ne'] using hω'
            · intro hω
              have hω' : a * (n : ℝ) < a * W ω := by
                exact mul_lt_mul_of_pos_left hω ha
              simpa [W, mul_assoc, ha.ne'] using hω'
      _ = ∞ := hW_tail_eq_top
  have hB_limsup_one : P (limsup B atTop) = 1 := by
    simpa using ProbabilityTheory.measure_limsup_eq_one (μ := P) (s := B) hB_meas hB_indep hB_tsum
  have hB_limsup_ae : ∀ᵐ ω ∂P, ω ∈ limsup B atTop := by
    rw [ae_iff]
    have hcompl : P ((limsup B atTop)ᶜ) = 0 := by
      have hB_limsup_meas : MeasurableSet (limsup B atTop) := by
        rw [limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
          MeasurableSet.iUnion fun _ => hB_meas m
      rw [measure_compl hB_limsup_meas (measure_ne_top P _), hB_limsup_one, measure_univ]
      simp
    simpa only [Set.compl_def] using hcompl
  filter_upwards [hB_limsup_ae, ae_all_iff.2 hY_ae] with ω hω hEq
  have hshift_top :
      (∑' n, ENNReal.ofReal (Real.exp (Y n ω) * (c : ℝ) ^ (n + 1))) = ∞ := by
    have hfreq : ∃ᶠ n in atTop, (-Real.log (c : ℝ)) * n < Y n ω := by
      simpa [B, a, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq] using hω
    exact tsum_exp_mul_pow_succ_eq_top_of_frequently_lt Y c hfreq
  have hseries_eq :
      (∑' n, ENNReal.ofReal (Real.exp (Y n ω) * (c : ℝ) ^ (n + 1))) =
        weightedExpSeries X c ω := by
    rw [weightedExpSeries]
    refine tsum_congr fun n ↦ ?_
    rw [hEq n]
  simpa [hseries_eq] using hshift_top

end ProbabilityTheory
