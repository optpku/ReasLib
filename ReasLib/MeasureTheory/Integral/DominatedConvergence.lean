/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dominated convergence in measure

A sequence of integrable real functions converging in measure and dominated in
absolute value by a common integrable majorant converges in L¹ to an integrable
limit. Its integrals therefore converge to the integral of that limit.

For a first-countable parameter space, the module also proves continuity of a
parameter-dependent integral using almost-everywhere continuity in the parameter
and an integrable majorant.
-/

public section

namespace MeasureTheory

open Filter

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem unifTight_one_of_dominated
    {fSeq : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hg_integrable : Integrable g μ) (h_dom : ∀ n, ∀ᵐ x ∂μ, ‖fSeq n x‖ ≤ g x) :
    UnifTight fSeq 1 μ := by
  have hg_memLp : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_integrable
  have hg_tight : UnifTight (fun _ : ℕ ↦ g) 1 μ := unifTight_const ENNReal.one_ne_top hg_memLp
  intro ε hε
  obtain ⟨s, hμs, hs⟩ := hg_tight hε
  refine ⟨s, hμs, fun n ↦ ?_⟩
  have hle : ∀ᵐ x ∂μ, ‖sᶜ.indicator (fSeq n) x‖ ≤ sᶜ.indicator g x := by
    filter_upwards [h_dom n] with x hx
    by_cases hsx : x ∈ sᶜ
    · simp [Set.indicator_of_mem hsx]
      simpa [Real.norm_eq_abs] using hx
    · simp [Set.indicator_of_notMem hsx]
  exact (eLpNorm_mono_ae_real hle).trans (hs n)

private theorem uniformIntegrable_one_of_dominated
    {fSeq : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfSeq_integrable : ∀ n, Integrable (fSeq n) μ)
    (hg_integrable : Integrable g μ) (h_dom : ∀ n, ∀ᵐ x ∂μ, ‖fSeq n x‖ ≤ g x) :
    UniformIntegrable fSeq 1 μ := by
  have hg_memLp : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_integrable
  refine ⟨fun n ↦ (hfSeq_integrable n).aestronglyMeasurable,
    ?_, ?_⟩
  · have hg_unif : UnifIntegrable (fun _ : ℕ ↦ g) 1 μ :=
      unifIntegrable_const le_rfl ENNReal.one_ne_top hg_memLp
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hg_unif hε
    refine ⟨δ, hδpos, fun n s hs hμs ↦ ?_⟩
    have hle : ∀ᵐ x ∂μ, ‖s.indicator (fSeq n) x‖ ≤ s.indicator g x := by
      filter_upwards [h_dom n] with x hx
      by_cases hsx : x ∈ s
      · simp [Set.indicator_of_mem hsx]
        simpa [Real.norm_eq_abs] using hx
      · simp [Set.indicator_of_notMem hsx]
    exact (eLpNorm_mono_ae_real hle).trans (hδ n s hs hμs)
  refine ⟨(eLpNorm g 1 μ).toNNReal, fun n ↦ ?_⟩
  refine (eLpNorm_mono_ae_real (h_dom n)).trans ?_
  exact le_of_eq (ENNReal.coe_toNNReal hg_memLp.2.ne).symm

/-- If a sequence `(fₙ)` of integrable real-valued functions converges in measure to `f`
and each term is dominated almost everywhere in norm by an integrable function `g`,
then `f` is integrable and `fₙ` converges to `f` in `L¹`. -/
theorem TendstoInMeasure.integrable_and_tendsto_eLpNorm_one_of_dominated
    {f : Ω → ℝ} {fSeq : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfSeq_integrable : ∀ n, Integrable (fSeq n) μ)
    (h_tendsto : TendstoInMeasure μ fSeq atTop f) (hg_integrable : Integrable g μ)
    (h_dom : ∀ n, ∀ᵐ x ∂μ, ‖fSeq n x‖ ≤ g x) :
    Integrable f μ ∧ Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (nhds 0) := by
  have h_uniform : UniformIntegrable fSeq 1 μ :=
    uniformIntegrable_one_of_dominated hfSeq_integrable hg_integrable h_dom
  have h_tight : UnifTight fSeq 1 μ := unifTight_one_of_dominated hg_integrable h_dom
  have hf_integrable : Integrable f μ :=
    h_uniform.integrable_of_tendstoInMeasure h_tendsto
  refine ⟨hf_integrable, ?_⟩
  exact tendsto_Lp_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    h_uniform.aestronglyMeasurable
    (memLp_one_iff_integrable.mpr hf_integrable)
    h_uniform.unifIntegrable h_tight
    h_tendsto

/-- If a sequence `(fₙ)` of integrable real-valued functions converges in measure to `f`
and each term is dominated almost everywhere in norm by an integrable function `g`,
then the Bochner integrals of `fₙ` converge to the Bochner integral of `f`. -/
theorem TendstoInMeasure.tendsto_integral_of_dominated
    {f : Ω → ℝ} {fSeq : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfSeq_integrable : ∀ n, Integrable (fSeq n) μ)
    (h_tendsto : TendstoInMeasure μ fSeq atTop f) (hg_integrable : Integrable g μ)
    (h_dom : ∀ n, ∀ᵐ x ∂μ, ‖fSeq n x‖ ≤ g x) :
    Tendsto (fun n ↦ ∫ x, fSeq n x ∂μ) atTop (nhds (∫ x, f x ∂μ)) := by
  obtain ⟨hf_integrable, hL1⟩ :=
    TendstoInMeasure.integrable_and_tendsto_eLpNorm_one_of_dominated
      hfSeq_integrable h_tendsto hg_integrable h_dom
  -- Apply continuity of the Bochner integral with respect to `L¹` convergence.
  exact tendsto_integral_of_L1' f hf_integrable.aestronglyMeasurable
    (Filter.Eventually.of_forall hfSeq_integrable) hL1

/-- For a first-countable parameter space `X`, the integral `x ↦ ∫ ω, f x ω ∂μ` is continuous
at `x₀` if each section `f x` is integrable, `x ↦ f x ω` is continuous at `x₀` for almost every
`ω`, and for each `x` a common integrable majorant `bound` bounds `|f x ω|` almost everywhere. -/
theorem continuousAt_integral_of_integrable_dominated
    {X : Type v} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → Ω → ℝ} {x₀ : X} {bound : Ω → ℝ}
    (hf_integrable : ∀ x : X, Integrable (f x) μ)
    (hf_continuousAt : ∀ᵐ ω ∂μ, ContinuousAt (fun x ↦ f x ω) x₀)
    (h_bound_integrable : Integrable bound μ)
    (h_dom : ∀ x : X, ∀ᵐ ω ∂μ, |f x ω| ≤ bound ω) :
    ContinuousAt (fun x ↦ ∫ ω, f x ω ∂μ) x₀ := by
  -- Section integrability supplies a.e. strong measurability for dominated convergence.
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x ↦ (hf_integrable x).aestronglyMeasurable)
    ?_ h_bound_integrable hf_continuousAt
  refine Eventually.of_forall fun x ↦ ?_
  filter_upwards [h_dom x] with ω hω
  simpa [Real.norm_eq_abs] using hω

end MeasureTheory
