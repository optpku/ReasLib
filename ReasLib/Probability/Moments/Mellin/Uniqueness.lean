/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.Mellin
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness from Mellin transforms

Two probability laws on the nonnegative reals agree if their Mellin transforms
agree on an interval `[0, ε]` with `ε > 0` and one law has a finite positive
Mellin moment. On the positive half-line, taking logarithms converts the Mellin
transform to a moment-generating function. Uniqueness determines the positive
part, and the total probability determines the mass at zero.

The corresponding result for negative exponents follows by taking reciprocals.
Finiteness of a negative moment ensures that the laws used in this reduction
have zero mass at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

noncomputable section

section

variable {μ ν : Measure NNReal} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε ε₀ : ℝ}

/-- Pushing the positive-part log-pushforward forward by `exp`
recovers the original restriction to `(0, ∞)`. -/
private lemma map_exp_positiveLogRestrict (μ : Measure NNReal) :
    (((μ.restrict (Set.Ioi 0)).map (fun x : NNReal ↦ Real.log x)).map
      (fun y : ℝ ↦ (⟨Real.exp y, by positivity⟩ : NNReal))) = μ.restrict (Set.Ioi 0) := by
  -- Collapse the two pushforwards and then use `exp (log x) = x` on the restricted support.
  rw [Measure.map_map]
  · have hcomp :
        ((fun y : ℝ ↦ (⟨Real.exp y, by positivity⟩ : NNReal)) ∘ fun x : NNReal ↦ Real.log x)
          =ᵐ[μ.restrict (Set.Ioi 0)] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxR : 0 < (x : ℝ) := by
        exact_mod_cast hx
      exact Subtype.ext (Real.exp_log hxR)
    exact
      (Measure.map_congr hcomp).trans
        (Measure.map_id : Measure.map id (μ.restrict (Set.Ioi 0)) = _)
  · fun_prop
  · fun_prop

/-- For probability measures on `NNReal`, equality on `(0, ∞)`
already determines the atom at `0`, hence the whole measure. -/
private lemma measure_eq_of_restrictIoi_eq_of_isProbability
    (h : μ.restrict (Set.Ioi 0) = ν.restrict (Set.Ioi 0)) :
    μ = ν := by
  have hpos := congrArg (fun ρ : Measure NNReal ↦ ρ Set.univ) h
  simp only [Measure.restrict_apply_univ] at hpos
  have hcompl : (Set.Ioi (0 : NNReal))ᶜ = {0} := by
    ext x
    simp
  have hzero : μ (Set.Ioi 0)ᶜ = ν (Set.Ioi 0)ᶜ := by
    rw [measure_compl measurableSet_Ioi (measure_lt_top μ _).ne,
      measure_compl measurableSet_Ioi (measure_lt_top ν _).ne,
      measure_univ, measure_univ, hpos]
  have hrestrict_zero : μ.restrict (Set.Ioi 0)ᶜ = ν.restrict (Set.Ioi 0)ᶜ := by
    rw [hcompl] at hzero ⊢
    rw [Measure.restrict_singleton, Measure.restrict_singleton, hzero]
  calc
    μ = μ.restrict (Set.Ioi 0) + μ.restrict (Set.Ioi 0)ᶜ :=
      (Measure.restrict_add_restrict_compl measurableSet_Ioi).symm
    _ = ν.restrict (Set.Ioi 0) + ν.restrict (Set.Ioi 0)ᶜ := by rw [h, hrestrict_zero]
    _ = ν := Measure.restrict_add_restrict_compl measurableSet_Ioi

/-- A positive finite Mellin moment identifies the exponential
moments of the positive-part log-pushforward. -/
lemma mgf_logRestrict_eq_mellinTransform (μ : Measure NNReal) {s : ℝ}
    (hs : 0 < s) (hμ_moment : mellinTransform μ s < ∞) :
    Integrable (fun y : ℝ ↦ Real.exp (s * y))
        ((μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x) ∧
      ProbabilityTheory.mgf id
          ((μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x) s =
        (mellinTransform μ s).toReal := by
  let ρ : Measure ℝ := (μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (s * y))
  have hf_meas : AEMeasurable f ρ := by
    dsimp [f, ρ]
    fun_prop
  have hlog_ae : AEMeasurable (fun x : NNReal ↦ Real.log x) (μ.restrict (Set.Ioi 0)) := by
    exact (Real.measurable_log.comp measurable_coe_nnreal_real).aemeasurable
  have hlintegral : ∫⁻ y, f y ∂ρ = mellinTransform μ s := by
    -- Rewrite the log-pushforward integral back on `(0, ∞)` and simplify `exp (s * log x)`.
    rw [show ρ = (μ.restrict (Set.Ioi 0)).map (fun x : NNReal ↦ Real.log x) by rfl]
    rw [lintegral_map' hf_meas hlog_ae]
    change ∫⁻ x in Set.Ioi (0 : NNReal), ENNReal.ofReal (Real.exp (s * Real.log x)) ∂μ =
      mellinTransform μ s
    have hkernel :
        (fun x : NNReal ↦ ENNReal.ofReal (Real.exp (s * Real.log x))) =ᵐ[μ.restrict (Set.Ioi 0)]
          fun x ↦ (x : ℝ≥0∞) ^ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxR : 0 < (x : ℝ) := by
        exact_mod_cast hx
      have hlogexp : Real.exp (s * Real.log x) = (x : ℝ) ^ s := by
        rw [mul_comm, Real.rpow_def_of_pos hxR]
      rw [hlogexp]
      simpa using
        (ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (x : ℝ) by exact_mod_cast x.2) hs.le).symm
    rw [lintegral_congr_ae hkernel]
    have hsupport :
        Function.support (fun x : NNReal ↦ (x : ℝ≥0∞) ^ s) ⊆ Set.Ioi (0 : NNReal) := by
      intro x hx
      by_cases hx0 : x = 0
      · exfalso
        apply hx
        simp [hx0, hs]
      · simpa [pos_iff_ne_zero] using hx0
    exact setLIntegral_eq_of_support_subset hsupport
  have h_integrable_toReal :
      Integrable (fun y ↦ (f y).toReal) ρ := by
    exact integrable_toReal_of_lintegral_ne_top hf_meas (by
      rw [hlintegral]
      exact ne_of_lt hμ_moment)
  have h_integrable :
      Integrable (fun y : ℝ ↦ Real.exp (s * y)) ρ := by
    -- The `ENNReal.ofReal` kernel has the same real-valued `toReal`.
    simpa only [f, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h_integrable_toReal
  refine ⟨h_integrable, ?_⟩
  -- Evaluate the mgf by converting the nonnegative integral back to its `lintegral`.
  rw [ProbabilityTheory.mgf, integral_eq_lintegral_of_nonneg_ae]
  · change (∫⁻ y, f y ∂ρ).toReal = (mellinTransform μ s).toReal
    exact congrArg ENNReal.toReal hlintegral
  · exact Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le
  · exact h_integrable.aestronglyMeasurable

/-- Mellin equality on a positive real interval extends to equality of
the complex mgf on the corresponding vertical strip of the positive-part log-pushforwards. -/
private lemma complexMGF_logRestrict_eqOn_strip_of_mellinTransform_eq
    (μ ν : Measure NNReal) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {η : ℝ} (hη : 0 < η)
    (hμ_eta : mellinTransform μ η < ∞) (hν_eta : mellinTransform ν η < ∞)
    (h_eq : ∀ s ∈ Set.Ioo (0 : ℝ) η, mellinTransform μ s = mellinTransform ν s) :
    Set.EqOn
      (ProbabilityTheory.complexMGF id
        ((μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x))
      (ProbabilityTheory.complexMGF id
        ((ν.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x))
      {z : ℂ | z.re ∈ Set.Ioo 0 η} := by
  let ρ : Measure ℝ := (μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x
  let σ : Measure ℝ := (ν.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x
  let t : ℝ := η / 2
  have ht : t ∈ Set.Ioo (0 : ℝ) η := by
    dsimp [t]
    constructor <;> linarith
  have hρ0 : 0 ∈ ProbabilityTheory.integrableExpSet id ρ := by
    -- At exponent `0`, the kernel is the integrable constant `1`.
    change Integrable (fun x : ℝ ↦ Real.exp (0 * x)) ρ
    simp
  have hσ0 : 0 ∈ ProbabilityTheory.integrableExpSet id σ := by
    change Integrable (fun x : ℝ ↦ Real.exp (0 * x)) σ
    simp
  have hρ_eta : η ∈ ProbabilityTheory.integrableExpSet id ρ := by
    simpa [ρ, ProbabilityTheory.integrableExpSet] using
      (mgf_logRestrict_eq_mellinTransform μ hη hμ_eta).1
  have hσ_eta : η ∈ ProbabilityTheory.integrableExpSet id σ := by
    simpa [σ, ProbabilityTheory.integrableExpSet] using
      (mgf_logRestrict_eq_mellinTransform ν hη hν_eta).1
  have hρ_strip :
      Set.Ioo (0 : ℝ) η ⊆ interior (ProbabilityTheory.integrableExpSet id ρ) := by
    rw [isOpen_Ioo.subset_interior_iff]
    exact ProbabilityTheory.convex_integrableExpSet.Ioo_subset_of_mem_closure
      (subset_closure hρ0) (subset_closure hρ_eta)
  have hσ_strip :
      Set.Ioo (0 : ℝ) η ⊆ interior (ProbabilityTheory.integrableExpSet id σ) := by
    rw [isOpen_Ioo.subset_interior_iff]
    exact ProbabilityTheory.convex_integrableExpSet.Ioo_subset_of_mem_closure
      (subset_closure hσ0) (subset_closure hσ_eta)
  have hmgf_eq :
      ∀ s ∈ Set.Ioo (0 : ℝ) η, ProbabilityTheory.mgf id ρ s = ProbabilityTheory.mgf id σ s := by
    intro s hsIoo
    rw [(mgf_logRestrict_eq_mellinTransform μ hsIoo.1
        (mellinTransform_lt_top_of_le_exponent μ hsIoo.1.le hsIoo.2.le hμ_eta)).2]
    rw [(mgf_logRestrict_eq_mellinTransform ν hsIoo.1
        (mellinTransform_lt_top_of_le_exponent ν hsIoo.1.le hsIoo.2.le hν_eta)).2]
    rw [h_eq s hsIoo]
  have hρ_analytic :
      AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF id ρ) {z : ℂ | z.re ∈ Set.Ioo 0 η} := by
    intro z hz
    exact ProbabilityTheory.analyticOnNhd_complexMGF z (hρ_strip hz)
  have hσ_analytic :
      AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF id σ) {z : ℂ | z.re ∈ Set.Ioo 0 η} := by
    intro z hz
    exact ProbabilityTheory.analyticOnNhd_complexMGF z (hσ_strip hz)
  have h_real :
      ∃ᶠ x : ℝ in 𝓝[≠] t,
        ProbabilityTheory.complexMGF id ρ x = ProbabilityTheory.complexMGF id σ x := by
    -- Equality on the whole real interval gives the punctured-neighborhood input for the identity
    -- theorem at the midpoint `t`.
    have hIoo : ∀ᶠ x : ℝ in 𝓝[≠] t, x ∈ Set.Ioo (0 : ℝ) η :=
      mem_nhdsWithin_of_mem_nhds <| isOpen_Ioo.mem_nhds ht
    have hEq :
        ∀ᶠ x : ℝ in 𝓝[≠] t,
          ProbabilityTheory.complexMGF id ρ x = ProbabilityTheory.complexMGF id σ x := by
      filter_upwards [hIoo] with x hx
      rw [ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.complexMGF_ofReal, hmgf_eq x hx]
    exact Filter.Eventually.frequently hEq
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hρ_analytic hσ_analytic
    ((convex_Ioo (0 : ℝ) η).linear_preimage Complex.reLm).isPreconnected (z₀ := (t : ℂ)) ?_ ?_
  · simpa [t] using ht
  · rw [Filter.frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ (xs n : ℂ), ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
      constructor
      · exact Filter.tendsto_ofReal_iff.mpr hx_tendsto.1
      · simpa using hx_tendsto.2
    · simpa using hx_eq n

/-- Weighting a real measure by `exp (r * ·)` turns its characteristic
function into the strip value `complexMGF id _ (r + t * I)`. -/
private lemma charFun_expWeightedLogMeasure_eq_complexMGF (ρ : Measure ℝ) {r t : ℝ} :
    charFun
        (ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (r * y))) t =
      ProbabilityTheory.complexMGF id ρ (r + t * Complex.I) := by
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (r * y))
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_lt_top : ∀ᵐ y ∂ρ, f y < ∞ := by
    filter_upwards with y
    simp [f]
  -- Rewrite the weighted characteristic function as a plain integral on `ρ`.
  rw [← ProbabilityTheory.complexMGF_id_mul_I
    (μ := ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (r * y))) t]
  rw [ProbabilityTheory.complexMGF, ProbabilityTheory.complexMGF]
  rw [integral_withDensity_eq_integral_toReal_smul hf hf_lt_top]
  -- The density contributes the real factor `exp (r * y)`, which combines into the complex
  -- exponential at `r + t * I`.
  refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
  have hmul :
      ((r : ℂ) * y) + (((t : ℂ) * Complex.I) * y) = (r + t * Complex.I) * y := by
    ring
  change (f y).toReal • Complex.exp ((t : ℂ) * Complex.I * y) =
    Complex.exp (((r : ℂ) + (t : ℂ) * Complex.I) * y)
  have hreal : (ENNReal.ofReal (Real.exp (r * y))).toReal = Real.exp (r * y) := by
    simp [Real.exp_nonneg]
  rw [hreal]
  change ((Real.exp (r * y) : ℂ) * Complex.exp ((t : ℂ) * Complex.I * y)) =
    Complex.exp (((r : ℂ) + (t : ℂ) * Complex.I) * y)
  rw [show ((Real.exp (r * y) : ℝ) : ℂ) = Complex.exp ((r : ℂ) * y) by
    simp [Complex.ofReal_exp]]
  rw [← Complex.exp_add, hmul]

/-- Equality of the exponentially weighted `withDensity` measures
forces equality of the original measures. -/
private lemma measure_eq_of_expWeighted_eq (ρ σ : Measure ℝ) (r : ℝ)
    (h :
      ρ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r * y))) =
        σ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r * y)))) :
    ρ = σ := by
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (r * y))
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_ne_zero_ρ : ∀ᵐ y ∂ρ, f y ≠ 0 := by
    filter_upwards with y
    simp [f, Real.exp_pos]
  have hf_ne_top_ρ : ∀ᵐ y ∂ρ, f y ≠ ∞ := by
    filter_upwards with y
    simp [f]
  have hf_ne_zero_σ : ∀ᵐ y ∂σ, f y ≠ 0 := by
    filter_upwards with y
    simp [f, Real.exp_pos]
  have hf_ne_top_σ : ∀ᵐ y ∂σ, f y ≠ ∞ := by
    filter_upwards with y
    simp [f]
  -- Apply the inverse density on both sides to recover the original measures.
  have h_inv :=
    congrArg (fun τ : Measure ℝ ↦ τ.withDensity fun y ↦ (f y)⁻¹) h
  calc
    ρ = (ρ.withDensity f).withDensity (fun y ↦ (f y)⁻¹) := by
      symm
      exact MeasureTheory.withDensity_inv_same hf hf_ne_zero_ρ hf_ne_top_ρ
    _ = (σ.withDensity f).withDensity (fun y ↦ (f y)⁻¹) := by
      simpa [f] using h_inv
    _ = σ := by
      exact MeasureTheory.withDensity_inv_same hf hf_ne_zero_σ hf_ne_top_σ

/-- Two nonnegative probability laws coincide if they agree in Mellin transform on `[0, ε]`
for some `ε > 0` and the first law has a finite moment of some positive order. -/
theorem measure_eq_of_mellinTransform_eqOn_Icc
    (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hμ_moment : mellinTransform μ ε₀ < ∞)
    (h_eq : ∀ s ∈ Set.Icc (0 : ℝ) ε,
      mellinTransform μ s = mellinTransform ν s) :
    μ = ν := by
  let η : ℝ := min ε ε₀
  have hη_pos : 0 < η := by
    exact lt_min hε hε₀
  have hμ_eta : mellinTransform μ η < ∞ := by
    exact mellinTransform_lt_top_of_le_exponent μ (le_of_lt hη_pos) (min_le_right _ _) hμ_moment
  have hη_mem : η ∈ Set.Icc (0 : ℝ) ε := by
    exact ⟨le_of_lt hη_pos, min_le_left _ _⟩
  have hν_eta : mellinTransform ν η < ∞ := by
    rw [← h_eq η hη_mem]
    exact hμ_eta
  let ρ : Measure ℝ := (μ.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x
  let σ : Measure ℝ := (ν.restrict (Set.Ioi 0)).map fun x : NNReal ↦ Real.log x
  have hρσ : ρ = σ := by
    let r : ℝ := η / 2
    have hr : r ∈ Set.Ioo (0 : ℝ) η := by
      dsimp [r]
      constructor <;> linarith
    have h_eq_strip :
        ∀ s ∈ Set.Ioo (0 : ℝ) η, mellinTransform μ s = mellinTransform ν s := by
      intro s hs
      exact h_eq s ⟨le_of_lt hs.1, le_trans hs.2.le (min_le_left _ _)⟩
    have hstrip :
        Set.EqOn (ProbabilityTheory.complexMGF id ρ) (ProbabilityTheory.complexMGF id σ)
          {z : ℂ | z.re ∈ Set.Ioo 0 η} := by
      -- Extend the real Mellin equality to the strip where the log-pushforward complex mgfs are
      -- analytic.
      simpa [ρ, σ] using
        complexMGF_logRestrict_eqOn_strip_of_mellinTransform_eq μ ν hη_pos hμ_eta hν_eta
          h_eq_strip
    have hμ_r : mellinTransform μ r < ∞ := by
      exact mellinTransform_lt_top_of_le_exponent μ hr.1.le hr.2.le hμ_eta
    have hν_r : mellinTransform ν r < ∞ := by
      exact mellinTransform_lt_top_of_le_exponent ν hr.1.le hr.2.le hν_eta
    have hρ_r_int :
        Integrable (fun y : ℝ ↦ Real.exp (r * y)) ρ := by
      simpa [ρ] using (mgf_logRestrict_eq_mellinTransform μ hr.1 hμ_r).1
    have hσ_r_int :
        Integrable (fun y : ℝ ↦ Real.exp (r * y)) σ := by
      simpa [σ] using (mgf_logRestrict_eq_mellinTransform ν hr.1 hν_r).1
    let τρ : Measure ℝ := ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (r * y))
    let τσ : Measure ℝ := σ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (r * y))
    have hweighted : τρ = τσ := by
      -- Compare the weighted measures through their characteristic functions, which are the strip
      -- values of the original complex mgfs on the vertical line `re = r`.
      refine @Measure.ext_of_charFun ℝ _ τρ τσ _ _ _ _ _
        (isFiniteMeasure_withDensity_ofReal hρ_r_int.2)
        (isFiniteMeasure_withDensity_ofReal hσ_r_int.2) ?_
      funext t
      rw [show τρ = ρ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r * y))) by rfl]
      rw [show τσ = σ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r * y))) by rfl]
      rw [charFun_expWeightedLogMeasure_eq_complexMGF ρ]
      rw [charFun_expWeightedLogMeasure_eq_complexMGF σ]
      exact hstrip (by simpa [r] using hr)
    -- Undo the exponential weight to recover equality of the original log-pushforwards.
    exact measure_eq_of_expWeighted_eq ρ σ r (by simpa [τρ, τσ] using hweighted)
  have hrestrict : μ.restrict (Set.Ioi 0) = ν.restrict (Set.Ioi 0) := by
    -- Map the equal log-pushforwards back by `exp` to recover equality on `(0, ∞)`.
    have hmap :=
      congrArg
        (fun τ : Measure ℝ ↦
          τ.map (fun y : ℝ ↦ (⟨Real.exp y, by positivity⟩ : NNReal)))
        hρσ
    change (((μ.restrict (Set.Ioi 0)).map (fun x : NNReal ↦ Real.log x)).map
        (fun y : ℝ ↦ (⟨Real.exp y, by positivity⟩ : NNReal))) =
      (((ν.restrict (Set.Ioi 0)).map (fun x : NNReal ↦ Real.log x)).map
        (fun y : ℝ ↦ (⟨Real.exp y, by positivity⟩ : NNReal))) at hmap
    rwa [map_exp_positiveLogRestrict, map_exp_positiveLogRestrict] at hmap
  exact measure_eq_of_restrictIoi_eq_of_isProbability hrestrict

/-- Two nonnegative probability laws coincide if their negative-exponent Mellin data `m(-s)` agree
for `s ∈ [0, ε]` with `ε > 0` and the first law has a finite negative Mellin moment. -/
theorem measure_eq_of_mellinTransform_neg_eqOn_Icc
    (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hμ_moment : mellinTransform μ (-ε₀) < ∞)
    (h_eq : ∀ s ∈ Set.Icc (0 : ℝ) ε,
      mellinTransform μ (-s) = mellinTransform ν (-s)) :
    μ = ν := by
  -- Pass to the inversion pushforwards, where negative Mellin data become positive Mellin data.
  have hμ0 : μ {0} = 0 := measure_zero_of_mellinTransform_neg_lt_top μ hε₀ hμ_moment
  let η : ℝ := min ε ε₀
  have hη_pos : 0 < η := by
    exact lt_min hε hε₀
  have hη_mem : η ∈ Set.Icc (0 : ℝ) ε := by
    exact ⟨le_of_lt hη_pos, min_le_left _ _⟩
  have hμ_eta : mellinTransform μ (-η) < ∞ := by
    exact mellinTransform_neg_lt_top_of_le_exponent μ (le_of_lt hη_pos) (min_le_right _ _)
      hμ_moment
  have hν_eta : mellinTransform ν (-η) < ∞ := by
    rw [← h_eq η hη_mem]
    exact hμ_eta
  have hν0 : ν {0} = 0 := measure_zero_of_mellinTransform_neg_lt_top ν hη_pos hν_eta
  have hμ_map : mellinTransform (μ.map fun x : NNReal ↦ x⁻¹) ε₀ < ∞ := by
    rw [mellinTransform_map_inv_eq_neg μ hμ0]
    exact hμ_moment
  have hmap_eq :
      ∀ s ∈ Set.Icc (0 : ℝ) ε,
        mellinTransform (μ.map fun x : NNReal ↦ x⁻¹) s =
          mellinTransform (ν.map fun x : NNReal ↦ x⁻¹) s := by
    intro s hs
    rw [mellinTransform_map_inv_eq_neg μ hμ0, mellinTransform_map_inv_eq_neg ν hν0]
    exact h_eq s hs
  have hInv : Measurable (fun x : NNReal ↦ x⁻¹) := measurable_id.inv
  have hmap : μ.map (fun x : NNReal ↦ x⁻¹) = ν.map (fun x : NNReal ↦ x⁻¹) :=
    measure_eq_of_mellinTransform_eqOn_Icc
      (μ := μ.map (fun x : NNReal ↦ x⁻¹)) (ν := ν.map (fun x : NNReal ↦ x⁻¹))
      hε hε₀ hμ_map hmap_eq
  -- Map once more by inversion and use involutivity to recover the original laws.
  have hmap_inv := congrArg (fun ρ : Measure NNReal ↦ ρ.map (fun x : NNReal ↦ x⁻¹)) hmap
  have hμ_back :
      (μ.map (fun x : NNReal ↦ x⁻¹)).map (fun x : NNReal ↦ x⁻¹) = μ := by
    rw [Measure.map_map hInv hInv]
    have hcongr : (fun x : NNReal ↦ (x⁻¹)⁻¹) =ᵐ[μ] id := by
      filter_upwards with x
      simp
    have hmap' :
        Measure.map (fun x : NNReal ↦ (x⁻¹)⁻¹) μ = Measure.map (fun x : NNReal ↦ x) μ :=
      Measure.map_congr hcongr
    calc
      Measure.map (fun x : NNReal ↦ (x⁻¹)⁻¹) μ = Measure.map id μ := hmap'
      _ = μ := Measure.map_id
  have hν_back :
      (ν.map (fun x : NNReal ↦ x⁻¹)).map (fun x : NNReal ↦ x⁻¹) = ν := by
    rw [Measure.map_map hInv hInv]
    have hcongr : (fun x : NNReal ↦ (x⁻¹)⁻¹) =ᵐ[ν] id := by
      filter_upwards with x
      simp
    have hmap' :
        Measure.map (fun x : NNReal ↦ (x⁻¹)⁻¹) ν = Measure.map (fun x : NNReal ↦ x) ν :=
      Measure.map_congr hcongr
    calc
      Measure.map (fun x : NNReal ↦ (x⁻¹)⁻¹) ν = Measure.map id ν := hmap'
      _ = ν := Measure.map_id
  exact hμ_back.symm.trans (hmap_inv.trans hν_back)

end

end

end ProbabilityTheory
