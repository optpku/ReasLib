module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import ReasLib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.GDelta.MetrizableSpace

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

/-- Viewing the pushforward of a probability measure under a measurable map as a finite
measure agrees with pushing forward its finite-measure view. -/
private lemma probabilityMeasureMap_toFiniteMeasure
    (ν : ProbabilityMeasure E₁) (φ : E₁ → E₂) (hφ : Measurable φ) :
    (ProbabilityMeasure.map ν hφ.aemeasurable).toFiniteMeasure = ν.toFiniteMeasure.map φ := by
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
    exact (IsGδ.setOf_continuousAt φ).measurableSet.compl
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
      Tendsto (fun n ↦ ProbabilityMeasure.map (νs n) hφ.aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.map ν hφ.aemeasurable)) := by
    rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
    simpa only [Function.comp_def, probabilityMeasureMap_toFiniteMeasure (φ := φ) (hφ := hφ)]
      using hMapFinite
  have hφlaw :
      HasLaw φ ((ProbabilityMeasure.map ν hφ.aemeasurable : ProbabilityMeasure E₂) : Measure E₂)
        (ν : Measure E₁) := by
    exact ⟨hφ.aemeasurable, rfl⟩
  have hφlawSeq :
      ∀ n,
        HasLaw φ
          ((ProbabilityMeasure.map (νs n) hφ.aemeasurable : ProbabilityMeasure E₂) : Measure E₂)
          ((νs n : ProbabilityMeasure E₁) : Measure E₁) := by
    intro n
    exact ⟨hφ.aemeasurable, rfl⟩
  have hCompLaw :
      HasLaw (φ ∘ X) ((ProbabilityMeasure.map ν hφ.aemeasurable : ProbabilityMeasure E₂) :
        Measure E₂) P := by
    -- Proof comment: the law of the limit composition is the pushforward of the limit law by `φ`.
    simpa [Function.comp] using HasLaw.comp hφlaw hXlaw
  have hCompMeas : ∀ n, AEMeasurable (φ ∘ Xn n) P := by
    intro n
    exact hφ.aemeasurable.comp_aemeasurable (hX.forall_aemeasurable n)
  have hMapProbComp :
      Tendsto
        (fun n ↦ ⟨P.map (φ ∘ Xn n), Measure.isProbabilityMeasure_map (hCompMeas n)⟩)
        atTop (𝓝 (ProbabilityMeasure.map ν hφ.aemeasurable)) := by
    have hSeqLaw :
        (fun n ↦ ⟨P.map (φ ∘ Xn n), Measure.isProbabilityMeasure_map (hCompMeas n)⟩) =
          fun n ↦ ProbabilityMeasure.map (νs n) hφ.aemeasurable := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      simpa [Function.comp] using (HasLaw.comp (hφlawSeq n) (hXnLaw n)).map_eq
    simpa [hSeqLaw] using hMapProb
  exact
    (tendstoInDistribution_iff_tendsto_limit_law hCompMeas hCompLaw).2 hMapProbComp

end MeasureTheory
