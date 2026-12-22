/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import ReasLib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.GDelta.MetrizableSpace
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Convergence in distribution

Convergence in distribution is expressed as weak convergence of probability
laws. Bounded nonnegative continuous tests have convergent lower integrals,
and general nonnegative continuous real tests give a lower limit inequality.

The continuous mapping theorem applies when the limit law gives zero mass
to the discontinuity set of the map. Slutsky's theorem on metric spaces
preserves a distributional limit when the distance between two sequences
tends to zero in probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

set_option backward.isDefEq.respectTransparency false

public section

open Filter ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

universe u v w x

variable {ι : Type u} {Ω : ι → Type v} {Ω' : Type w} {E : Type x}
variable {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
variable [TopologicalSpace E] [OpensMeasurableSpace E]
variable {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {μ' : Measure Ω'} [IsProbabilityMeasure μ']
variable {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}

-- The forward implication rewrites the limit of the weak convergence using `hZ.map_eq`.
-- The reverse implication combines weak convergence with almost everywhere measurability.
/-- If each `X i` is almost everywhere measurable under `μ i` and `Z` has law `ν`
under `μ'`, convergence in distribution of `X i` to `Z` along `l` is equivalent to
weak convergence of the laws of `X i` to the probability measure `ν`. -/
theorem tendstoInDistribution_iff_tendsto_limit_law
    (hX : ∀ i, AEMeasurable (X i) (μ i)) {ν : ProbabilityMeasure E}
    (hZ : HasLaw Z (ν : Measure E) μ') :
    TendstoInDistribution X l Z μ μ' ↔
      Tendsto
        (fun i ↦ ⟨(μ i).map (X i), Measure.isProbabilityMeasure_map (hX i)⟩) l (𝓝 ν) := by
  constructor
  · intro h
    have hν : (⟨μ'.map Z, Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩ :
        ProbabilityMeasure E) = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa using hZ.map_eq
    simpa [hν] using h.tendsto
  · intro h
    have hν : (⟨μ'.map Z, Measure.isProbabilityMeasure_map hZ.aemeasurable⟩ :
        ProbabilityMeasure E) = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa using hZ.map_eq
    refine ⟨hX, hZ.aemeasurable, ?_⟩
    simpa [hν] using h

/-- Under convergence in distribution along a filter, the lower integrals of a bounded
continuous nonnegative test function converge to its lower integral at the limit. -/
theorem TendstoInDistribution.tendsto_lintegral
    (h : TendstoInDistribution X l Z μ μ') (f : E →ᵇ ℝ≥0) :
    Tendsto (fun i ↦ ∫⁻ ω, (f (X i ω) : ℝ≥0∞) ∂μ i) l
      (𝓝 (∫⁻ ω, (f (Z ω) : ℝ≥0∞) ∂μ')) := by
  have htest := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h.tendsto) f
  have hf := f.continuous.measurable.coe_nnreal_ennreal
  have hZ : HasLaw Z (μ'.map Z) μ' := ⟨h.aemeasurable_limit, rfl⟩
  have hX (i : ι) : HasLaw (X i) ((μ i).map (X i)) (μ i) :=
    ⟨h.forall_aemeasurable i, rfl⟩
  simpa only [ProbabilityMeasure.coe_mk, ← hZ.lintegral_comp hf.aemeasurable,
    ← fun i ↦ (hX i).lintegral_comp hf.aemeasurable] using htest

variable {Ωs : ℕ → Type v} {ms : ∀ n, MeasurableSpace (Ωs n)}
variable {μs : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (μs n)]
variable {Xs : (n : ℕ) → Ωs n → E}

/-- The lower integral of a continuous nonnegative real test at a distributional limit
is at most the liminf of its lower integrals along the sequence, by Portmanteau. -/
theorem TendstoInDistribution.lintegral_le_liminf [HasOuterApproxClosed E]
    (h : TendstoInDistribution Xs atTop Z μs μ') {f : E → ℝ}
    (hf : Continuous f) (hf_nonneg : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂μ' ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f (Xs n ω)) ∂μs n) atTop := by
  have htest := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hf_nonneg (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG)
  have hZ : HasLaw Z (μ'.map Z) μ' := ⟨h.aemeasurable_limit, rfl⟩
  have hX (n : ℕ) : HasLaw (Xs n) ((μs n).map (Xs n)) (μs n) :=
    ⟨h.forall_aemeasurable n, rfl⟩
  have hf_meas := hf.measurable.ennreal_ofReal
  simpa only [ProbabilityMeasure.coe_mk, ← hZ.lintegral_comp hf_meas.aemeasurable,
    ← fun n ↦ (hX n).lintegral_comp hf_meas.aemeasurable] using htest

end MeasureTheory

namespace MeasureTheory

variable {Ω : Type u} {E₁ : Type v} {E₂ : Type w}
variable [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable [MeasurableSpace E₁] [MetricSpace E₁] [BorelSpace E₁]
variable [MeasurableSpace E₂] [MetricSpace E₂] [BorelSpace E₂]

omit [IsProbabilityMeasure P] [MetricSpace E₁] [BorelSpace E₁] in
/-- The law of `X`, viewed as a finite measure, gives mass zero to each measurable set whose
preimage under `X` is `P`-null. -/
private lemma lawNullDiscontinuitySet_ofPreimageNull
    {X : Ω → E₁} {ν : ProbabilityMeasure E₁} {U : Set E₁}
    (hXlaw : HasLaw X (ν : Measure E₁) P) (hU : MeasurableSet U)
    (hnull : P (X ⁻¹' U) = 0) :
    ν.toFiniteMeasure U = 0 := by
  apply (FiniteMeasure.null_iff_toMeasure_null ν.toFiniteMeasure U).mpr
  -- The law evaluates the mass of the set as the mass of the corresponding preimage.
  rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  exact (hXlaw.measure_eq (p := fun x ↦ x ∈ U) hU).symm.trans hnull

omit [MetricSpace E₁] [BorelSpace E₁] [MetricSpace E₂] [BorelSpace E₂] in
/-- Viewing the pushforward of a probability measure under a measurable map as a finite
measure agrees with pushing forward its finite-measure view. -/
private lemma probabilityMeasureMap_toFiniteMeasure
    (ν : ProbabilityMeasure E₁) (φ : E₁ → E₂) (hφ : Measurable φ) :
    (ProbabilityMeasure.mapAEMeasurable ν hφ.aemeasurable).toFiniteMeasure = ν.toFiniteMeasure.map φ := by
  -- Proof comment: both sides are the same pushforward measure, viewed through different owners.
  apply FiniteMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]

-- Proof sketch: pass to the laws of `X n` and `X`, apply the finite-measure statement of the
-- continuous mapping theorem to those laws, and rewrite the resulting pushed-forward laws as the
-- laws of `φ ∘ X n` and `φ ∘ X`.
/-- If `X n` converges in distribution to `X` and `X` hits the discontinuity
set of the measurable map `φ` only on a `P`-null event, then `φ ∘ X n` converges in distribution
to `φ ∘ X`. -/
theorem TendstoInDistribution.comp_of_preimage_null_discontinuity
    {Xn : ℕ → Ω → E₁} {X : Ω → E₁} {φ : E₁ → E₂} (hφ : Measurable φ)
    (hdisc : P (X ⁻¹' {x : E₁ | ¬ ContinuousAt φ x}) = 0)
    (hX : TendstoInDistribution Xn atTop X (fun _ ↦ P) P) :
    TendstoInDistribution (fun n ↦ φ ∘ Xn n) atTop (φ ∘ X) (fun _ ↦ P) P := by
  let ν : ProbabilityMeasure E₁ :=
    ⟨P.map X, Measure.isProbabilityMeasure_map hX.aemeasurable_limit⟩
  let νs : ℕ → ProbabilityMeasure E₁ :=
    fun n ↦ ⟨P.map (Xn n), Measure.isProbabilityMeasure_map (hX.forall_aemeasurable n)⟩
  have hXlaw : HasLaw X (ν : Measure E₁) P := by
    exact ⟨hX.aemeasurable_limit, rfl⟩
  have hXnLaw : ∀ n, HasLaw (Xn n) ((νs n : ProbabilityMeasure E₁) : Measure E₁) P := by
    intro n
    exact ⟨hX.forall_aemeasurable n, rfl⟩
  have hν : Tendsto νs atTop (𝓝 ν) :=
    (tendstoInDistribution_iff_tendsto_limit_law hX.forall_aemeasurable hXlaw).1 hX
  have hsubν : ν.toFiniteMeasure.mass ≤ 1 := by
    exact ν.mass_toFiniteMeasure.le
  have hsubνs : ∀ n, (νs n).toFiniteMeasure.mass ≤ 1 := by
    intro n
    exact (νs n).mass_toFiniteMeasure.le
  have hdiscMeas : MeasurableSet {x : E₁ | ¬ ContinuousAt φ x} := by
    -- Proof comment: the continuity set is `Gδ`, hence its complement is measurable.
    exact (IsGδ.setOfPred_continuousAt φ).measurableSet.compl
  have hdiscν : ν.toFiniteMeasure {x : E₁ | ¬ ContinuousAt φ x} = 0 :=
    lawNullDiscontinuitySet_ofPreimageNull
      (hXlaw := hXlaw) (hU := hdiscMeas) (hnull := hdisc)
  have hνFinite :
      Tendsto (fun n ↦ (νs n).toFiniteMeasure) atTop (𝓝 ν.toFiniteMeasure) := by
    -- Proof comment: weak convergence on `ProbabilityMeasure` is the same topology transported
    -- through `toFiniteMeasure`.
    simpa only [Function.comp_def] using
      (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds
        (F := atTop) (μs := νs) (μ₀ := ν)).mp hν
  have hMapFinite :
      Tendsto (fun n ↦ (νs n).toFiniteMeasure.map φ) atTop (𝓝 (ν.toFiniteMeasure.map φ)) :=
    FiniteMeasure.tendsto_map_of_null_discontinuity
      (fun n ↦ (νs n).toFiniteMeasure) ν.toFiniteMeasure φ hφ hsubν hsubνs hdiscν hνFinite
  have hMapProb :
      Tendsto (fun n ↦ ProbabilityMeasure.mapAEMeasurable (νs n) hφ.aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.mapAEMeasurable ν hφ.aemeasurable)) := by
    rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
    simpa only [Function.comp_def, probabilityMeasureMap_toFiniteMeasure (φ := φ) (hφ := hφ)]
      using hMapFinite
  have hφlaw :
      HasLaw φ ((ProbabilityMeasure.mapAEMeasurable ν hφ.aemeasurable : ProbabilityMeasure E₂) : Measure E₂)
        (ν : Measure E₁) := by
    exact ⟨hφ.aemeasurable, rfl⟩
  have hφlawSeq :
      ∀ n,
        HasLaw φ
          ((ProbabilityMeasure.mapAEMeasurable (νs n) hφ.aemeasurable : ProbabilityMeasure E₂) : Measure E₂)
          ((νs n : ProbabilityMeasure E₁) : Measure E₁) := by
    intro n
    exact ⟨hφ.aemeasurable, rfl⟩
  have hCompLaw :
      HasLaw (φ ∘ X) ((ProbabilityMeasure.mapAEMeasurable ν hφ.aemeasurable : ProbabilityMeasure E₂) :
        Measure E₂) P := by
    -- Proof comment: the law of the limit composition is the pushforward of the limit law by `φ`.
    simpa [Function.comp] using HasLaw.comp hφlaw hXlaw
  have hCompMeas : ∀ n, AEMeasurable (φ ∘ Xn n) P := by
    intro n
    exact hφ.aemeasurable.comp_aemeasurable (hX.forall_aemeasurable n)
  have hMapProbComp :
      Tendsto
        (fun n ↦ ⟨P.map (φ ∘ Xn n), Measure.isProbabilityMeasure_map (hCompMeas n)⟩)
        atTop (𝓝 (ProbabilityMeasure.mapAEMeasurable ν hφ.aemeasurable)) := by
    have hSeqLaw :
        (fun n ↦ ⟨P.map (φ ∘ Xn n), Measure.isProbabilityMeasure_map (hCompMeas n)⟩) =
          fun n ↦ ProbabilityMeasure.mapAEMeasurable (νs n) hφ.aemeasurable := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      simpa [Function.comp] using (HasLaw.comp (hφlawSeq n) (hXnLaw n)).map_eq
    simpa [hSeqLaw] using hMapProb
  exact
    (tendstoInDistribution_iff_tendsto_limit_law hCompMeas hCompLaw).2 hMapProbComp

end MeasureTheory

namespace MeasureTheory

universe u v w

variable {Ω : Type u} {Ω' : Type v} {E : Type w}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
variable [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Slutsky's theorem for metric spaces. If `X n` converges in distribution to `Z`,
each `Y n` is almost everywhere measurable, and the distance between `X n` and `Y n`
converges in probability to zero, then `Y n` converges in distribution to `Z`. -/
theorem TendstoInDistribution.of_tendstoInMeasure_dist
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ μ) μ')
    (hXY : TendstoInMeasure μ (fun n ω ↦ dist (X n ω) (Y n ω)) atTop (fun _ ↦ (0 : ℝ)))
    (hY : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution Y atTop Z (fun _ ↦ μ) μ' := by
  have hZ : AEMeasurable Z μ' := hX.aemeasurable_limit
  have hX_meas : ∀ n, AEMeasurable (X n) μ := hX.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices
      ∀ (F : E → ℝ) (_ : ∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C)
        (_ : ∃ L, LipschitzWith L F),
        Tendsto (fun n ↦ ∫ ω, F ω ∂(μ.map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL : L = 0 ∨ 0 < L := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    have h_prob n : IsProbabilityMeasure (μ.map (Y n)) := Measure.isProbabilityMeasure_map (hY n)
    have : IsProbabilityMeasure (μ'.map Z) := Measure.isProbabilityMeasure_map hZ
    simp
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices
      ∀ ε > 0,
        ∀ᶠ n in atTop, |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
        + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂(μ.map (Y n))) (∫ ω, F ω ∂(μ.map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have hFY_meas : AEMeasurable (fun x ↦ F (Y n x)) μ :=
      hF_cont.measurable.comp_aemeasurable (hY n)
    have hFX_meas : AEMeasurable (fun x ↦ F (X n x)) μ :=
      hF_cont.measurable.comp_aemeasurable (hX_meas n)
    have hdist : AEMeasurable (fun x ↦ dist (Y n x) (X n x)) μ := (hY n).dist (hX_meas n)
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) μ := by
      refine Integrable.of_bound hFY_meas.aestronglyMeasurable (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) μ := by
      refine Integrable.of_bound hFX_meas.aestronglyMeasurable (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) μ :=
      (h_int_Y.sub h_int_X).norm
    rw [integral_map (hY n) hF_cont.aestronglyMeasurable,
      integral_map (hX_meas n) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc
      ‖∫ a, F (Y n a) - F (X n a) ∂μ‖ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ = ∫ a in {x | dist (Y n x) (X n x) < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂μ
          + ∫ a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, ‖F (Y n a) - F (X n a)‖ ∂μ := by
            symm
            simp_rw [← not_lt]
            refine integral_add_compl₀ ?_ h_int_sub
            exact nullMeasurableSet_lt hdist (by fun_prop)
      _ ≤ ∫ a in {x | dist (Y n x) (X n x) < ε / 2}, L * (ε / 2) ∂μ
          + ∫ a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, M ∂μ := by
            gcongr ?_ + ?_
            · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
              · exact nullMeasurableSet_lt hdist (by fun_prop)
              · intro x hx
                simpa [Real.dist_eq] using hF_lip.dist_le_mul_of_le hx.le
            · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
              simpa [Real.dist_eq] using hF_bounded (Y n a) (X n a)
      _ = L * (ε / 2) * μ.real {x | dist (Y n x) (X n x) < ε / 2}
          + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, smul_eq_mul]
            ring
      _ ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
            rw [mul_assoc]
            gcongr
            grw [measureReal_le_one, mul_one]
  have hXY' : Tendsto (fun n ↦ μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}) atTop (𝓝 0) := by
    have hXY_dist := (tendstoInMeasure_iff_measureReal_dist.1 hXY) (ε / 2) (by positivity)
    simpa [Real.dist_eq, abs_of_nonneg, dist_nonneg, dist_comm] using hXY_dist
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
        + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    suffices
        Tendsto
          (fun n ↦ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
            + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|)
          atTop (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ hXY')).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · replace hX := hX.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hX
      simpa [tendsto_iff_dist_tendsto_zero] using! hX F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn
  exact (h_le n).trans_lt hn

end MeasureTheory
