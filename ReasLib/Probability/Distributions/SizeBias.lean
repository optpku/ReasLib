/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Size-biased probability measures

For a law on the nonnegative reals with finite first moment, `sizeBias` normalizes
the measure weighted by the identity function. When the first moment is positive,
the mass of a measurable set is its contribution to the first moment divided by
the total first moment.

For a nonnegative random variable of mean one, the upper tail of its size-biased
law is the truncated first moment of the original variable. A family of such
size-biased laws is tight exactly when the original variables are uniformly
integrable in `L¹`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

universe u v

namespace MeasureTheory.ProbabilityMeasure

/-- The first moment of a probability law on `NNReal`, written as a Lebesgue integral in
`ℝ≥0∞`. -/
noncomputable def firstMoment (μ : ProbabilityMeasure NNReal) : ENNReal :=
  ∫⁻ x, (x : ENNReal) ∂(μ : Measure NNReal)

/-- A probability law with unit first moment has positive first moment. -/
theorem firstMoment_pos_of_eq_one
    {μ : ProbabilityMeasure NNReal}
    (hmean : firstMoment μ = 1) :
    0 < firstMoment μ := by
  simp [hmean]

/-- A probability law with unit first moment has finite first moment. -/
theorem firstMoment_lt_top_of_eq_one
    {μ : ProbabilityMeasure NNReal}
    (hmean : firstMoment μ = 1) :
    firstMoment μ < ∞ := by
  simp [hmean]

private noncomputable def sizeBiasWeight (μ : ProbabilityMeasure NNReal)
    (hmean_finite : firstMoment μ < ∞) :
    FiniteMeasure NNReal :=
  ⟨(μ : Measure NNReal).withDensity fun x ↦ (x : ENNReal),
    isFiniteMeasure_withDensity hmean_finite.ne⟩

private theorem sizeBiasWeight_mass (μ : ProbabilityMeasure NNReal)
    (hmean_finite : firstMoment μ < ∞) :
    ((sizeBiasWeight μ hmean_finite).mass : ENNReal) =
      firstMoment μ := by
  rw [FiniteMeasure.ennreal_mass]
  change ((μ : Measure NNReal).withDensity fun x ↦ (x : ENNReal)) Set.univ =
    firstMoment μ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, firstMoment]

private theorem sizeBiasWeight_ne_zero (μ : ProbabilityMeasure NNReal)
    (hmean_pos : 0 < firstMoment μ)
    (hmean_finite : firstMoment μ < ∞) :
    sizeBiasWeight μ hmean_finite ≠ 0 := by
  refine (FiniteMeasure.mass_nonzero_iff _).mp ?_
  rw [← ENNReal.coe_ne_zero, sizeBiasWeight_mass]
  exact hmean_pos.ne'

/-- The size-biased distribution attached to a probability law on `NNReal` is the canonical
normalization of the weighted measure `x μ(dx)` by the first moment. Since
`FiniteMeasure.normalize` uses a default probability measure at zero mass, the construction also applies to laws with zero first moment. -/
noncomputable def sizeBias (μ : ProbabilityMeasure NNReal)
    (hmean_finite : firstMoment μ < ∞) :
    ProbabilityMeasure NNReal :=
  (sizeBiasWeight μ hmean_finite).normalize

/-- Under the unit-mean hypothesis, the size-biased distribution is the normalization of
`x μ(dx)` with normalization constant `1`. -/
noncomputable def sizeBiasOfUnitMean (μ : ProbabilityMeasure NNReal)
    (hmean : firstMoment μ = 1) :
    ProbabilityMeasure NNReal :=
  sizeBias μ (firstMoment_lt_top_of_eq_one hmean)

/-- For a measurable set `A`, the size-biased law satisfies
`\hat P(A) = m_P⁻¹ \int_A x \, P(dx)` whenever the first moment `m_P` is positive and finite. -/
theorem sizeBias_apply (μ : ProbabilityMeasure NNReal)
    (hmean_pos : 0 < firstMoment μ)
    (hmean_finite : firstMoment μ < ∞) {s : Set NNReal}
    (hs : MeasurableSet s) :
    (sizeBias μ hmean_finite : Measure NNReal) s =
      (firstMoment μ)⁻¹ *
        ∫⁻ x in s, (x : ENNReal) ∂(μ : Measure NNReal) := by
  rw [sizeBias,
    (sizeBiasWeight μ hmean_finite).toMeasure_normalize_eq_of_nonzero
      (sizeBiasWeight_ne_zero μ hmean_pos hmean_finite),
    Measure.smul_apply]
  change (((sizeBiasWeight μ hmean_finite).mass⁻¹ : NNReal) : ENNReal) *
      ((μ : Measure NNReal).withDensity fun x ↦ (x : ENNReal)) s =
    (firstMoment μ)⁻¹ *
      ∫⁻ x in s, (x : ENNReal) ∂(μ : Measure NNReal)
  rw [withDensity_apply _ hs]
  change (((sizeBiasWeight μ hmean_finite).mass⁻¹ : NNReal) : ENNReal) *
      ∫⁻ x in s, (x : ENNReal) ∂(μ : Measure NNReal) =
    (firstMoment μ)⁻¹ *
      ∫⁻ x in s, (x : ENNReal) ∂(μ : Measure NNReal)
  rw [← sizeBiasWeight_mass μ hmean_finite]
  simp [sizeBiasWeight_ne_zero μ hmean_pos hmean_finite]

/-- Under the unit-mean hypothesis, the general size-biased formula simplifies to
`\hat P(A) = ∫_A x \, P(dx)`. -/
theorem sizeBiasOfUnitMean_apply (μ : ProbabilityMeasure NNReal)
    (hmean : firstMoment μ = 1) {s : Set NNReal}
    (hs : MeasurableSet s) :
    (sizeBiasOfUnitMean μ hmean : Measure NNReal) s =
      ∫⁻ x in s, (x : ENNReal) ∂(μ : Measure NNReal) := by
  rw [sizeBiasOfUnitMean]
  rw [sizeBias_apply μ (firstMoment_pos_of_eq_one hmean)
    (firstMoment_lt_top_of_eq_one hmean) hs]
  simp [hmean]

/-- Pushing a probability law forward by a nonnegative random variable turns its first moment into
the integral of that random variable. -/
theorem firstMoment_map {Ω : Type v} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {X : Ω → NNReal} (hX : AEMeasurable X (P : Measure Ω)) :
    firstMoment (P.map hX) =
      ∫⁻ ω, X ω ∂(P : Measure Ω) := by
  rw [firstMoment, ProbabilityMeasure.toMeasure_map]
  simpa using
    (lintegral_map' measurable_coe_nnreal_ennreal.aemeasurable hX)

/-- If a nonnegative random variable has mean `1`, then the first moment of its pushed-forward law
is also `1`. -/
theorem firstMoment_map_eq_one {Ω : Type v} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω)
    {X : Ω → NNReal} (hX : AEMeasurable X (P : Measure Ω))
    (hmean : ∫⁻ ω, X ω ∂(P : Measure Ω) = 1) :
    firstMoment (P.map hX) = 1 := by
  rw [firstMoment_map P hX]
  exact hmean

/-- The size-biased law of the distribution of a nonnegative unit-mean random variable. -/
noncomputable def sizeBiasOfUnitMeanMap {Ω : Type v} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω)
    (X : Ω → NNReal) (hX : AEMeasurable X (P : Measure Ω))
    (hmean : ∫⁻ ω, X ω ∂(P : Measure Ω) = 1) :
    ProbabilityMeasure NNReal :=
  sizeBiasOfUnitMean (P.map hX) (firstMoment_map_eq_one P hX hmean)

/-- The strict upper tail of the size-biased law at level `R`
matches the truncated first moment of the original nonnegative random variable. -/
lemma sizeBiasOfUnitMeanMap_apply_Ioi
    {Ω : Type v} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {X : Ω → NNReal} (hX : AEMeasurable X (P : Measure Ω))
    (hmean : ∫⁻ ω, X ω ∂(P : Measure Ω) = 1) (R : ℝ) (hR : 0 ≤ R) :
    (sizeBiasOfUnitMeanMap P X hX hmean : Measure NNReal) (Set.Ioi R.toNNReal) =
      ∫⁻ ω in {ω | R < X ω}, (X ω : ENNReal) ∂(P : Measure Ω) := by
  have hs : MeasurableSet (Set.Ioi R.toNNReal : Set NNReal) := measurableSet_Ioi
  have hsTail : NullMeasurableSet {ω | R.toNNReal < X ω} (P : Measure Ω) := by
    simpa [Set.preimage] using hX.nullMeasurableSet_preimage hs
  -- Rewrite the tail mass of the pushed-forward law as an indicator integral on `Ω`.
  calc
    (sizeBiasOfUnitMeanMap P X hX hmean : Measure NNReal) (Set.Ioi R.toNNReal) =
        ∫⁻ x in Set.Ioi R.toNNReal, (x : ENNReal) ∂((P.map hX : ProbabilityMeasure NNReal) :
          Measure NNReal) := by
          simpa [sizeBiasOfUnitMeanMap] using
            sizeBiasOfUnitMean_apply
              (μ := P.map hX)
              (hmean := firstMoment_map_eq_one P hX hmean) hs
    _ = ∫⁻ ω, (Set.Ioi R.toNNReal).indicator (fun x : NNReal ↦ (x : ENNReal)) (X ω) ∂
          (P : Measure Ω) := by
          rw [← lintegral_indicator hs]
          rw [ProbabilityMeasure.toMeasure_map]
          exact
            (MeasureTheory.lintegral_map'
              (((measurable_coe_nnreal_ennreal).indicator hs).aemeasurable) hX)
    _ = ∫⁻ ω, ({ω | R.toNNReal < X ω}.indicator fun ω ↦ (X ω : ENNReal)) ω ∂
          (P : Measure Ω) := by
          refine lintegral_congr_ae ?_
          filter_upwards with ω
          by_cases h : R.toNNReal < X ω <;> simp [Set.indicator, h]
    _ = ∫⁻ ω in {ω | R.toNNReal < X ω}, (X ω : ENNReal) ∂(P : Measure Ω) := by
          rw [MeasureTheory.lintegral_indicator₀ hsTail]
    _ = ∫⁻ ω in {ω | R < X ω}, (X ω : ENNReal) ∂(P : Measure Ω) := by
          rw [show {ω | R.toNNReal < X ω} = {ω | R < X ω} by
            ext ω
            exact Real.toNNReal_lt_iff_lt_coe hR]

/-- The `L¹` cutoff seminorm of a nonnegative family is its truncated
first moment over the corresponding non-strict tail set. -/
private lemma eLpNorm_cutoff_eq_tailIntegral
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → NNReal}
    (hf : AEMeasurable f μ) (C : NNReal) :
    eLpNorm ({ω | C ≤ ‖(f ω : ℝ)‖₊}.indicator fun ω ↦ (f ω : ℝ)) 1 μ =
      ∫⁻ ω in {ω | (C : ℝ) ≤ f ω}, (f ω : ENNReal) ∂μ := by
  have hs : NullMeasurableSet {ω | C ≤ f ω} μ := by
    simpa [Set.preimage] using
      (hf.nullMeasurableSet_preimage (measurableSet_Ici (a := C)))
  -- Expand the `L¹` seminorm and simplify the cutoff indicator pointwise.
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
  calc
    ∫⁻ ω, ‖({ω | C ≤ ‖(f ω : ℝ)‖₊}.indicator fun ω ↦ (f ω : ℝ)) ω‖ₑ ∂μ =
        ∫⁻ ω, ‖({ω | C ≤ f ω}.indicator fun ω ↦ (f ω : ℝ)) ω‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards with ω
        by_cases hω : C ≤ f ω <;> simp [hω]
    _ = ∫⁻ ω, ({ω | C ≤ f ω}.indicator fun ω ↦ (f ω : ENNReal)) ω ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards with ω
        by_cases hω : C ≤ f ω <;> simp [hω]
    _ = ∫⁻ ω in {ω | C ≤ f ω}, (f ω : ENNReal) ∂μ := by
        rw [MeasureTheory.lintegral_indicator₀ hs]
    _ = ∫⁻ ω in {ω | (C : ℝ) ≤ f ω}, (f ω : ENNReal) ∂μ := by
        rw [show {ω | C ≤ f ω} = {ω | (C : ℝ) ≤ f ω} by
          ext ω
          change C ≤ f ω ↔ (C : ℝ) ≤ (f ω : ℝ)
          constructor
          · intro h
            exact_mod_cast h
          · intro h
            exact_mod_cast h]

/-- On `NNReal`, the complement of the closed ball centered at `0`
with radius `r` is the strict upper tail `Set.Ioi r.toNNReal`. -/
private lemma compl_closedBall_zero_eq_Ioi (r : ℝ) (hr : 0 ≤ r) :
    ((Metric.closedBall (0 : NNReal) r)ᶜ : Set NNReal) = Set.Ioi r.toNNReal := by
  ext x
  simp [NNReal.closedBall_zero_eq_Icc hr]

-- Proof sketch: rewrite tightness of the size-biased laws via complements of closed balls around
-- `0 : NNReal`, identify those complements with strict tails `Set.Ioi r.toNNReal`, and use the
-- size-biased tail formula to transport the estimate back to truncated first moments of `X i`.
-- The same truncated first moments are exactly the `L¹` cutoff seminorms appearing in the owner
-- predicate `UniformIntegrable` for the associated real-valued family.
/-- For a family of nonnegative unit-mean random variables, the size-biased laws
of their distributions form a tight family if and only if the family is uniformly integrable when
viewed as real-valued random variables. -/
theorem isTightMeasureSet_range_sizeBias_iff_uniformIntegrable
    {I : Type u} {Ω : Type v} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : I → Ω → NNReal) (hX : ∀ i, AEMeasurable (X i) (P : Measure Ω))
    (hmean : ∀ i, ∫⁻ ω, X i ω ∂(P : Measure Ω) = 1) :
    IsTightMeasureSet
      (Set.range fun i ↦
        (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)) ↔
      UniformIntegrable (fun i ω ↦ (X i ω : ℝ)) 1 (P : Measure Ω) := by
  have hXreal :
      ∀ i, AEMeasurable (fun ω ↦ (X i ω : ℝ)) (P : Measure Ω) := fun i ↦
        (hX i).coe_nnreal_real
  -- Route correction: on `NNReal`, tightness is expressed by closed-ball complements, not norms.
  constructor
  · intro htight
    refine MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun i ↦ (hXreal i).aestronglyMeasurable) ?_
    intro ε hε
    have htail :
        Tendsto
          (fun r : ℝ ↦
            ⨆ ν ∈ Set.range fun i ↦
              (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal),
              ν ((Metric.closedBall (0 : NNReal) r)ᶜ))
          atTop (nhds 0) :=
      (MeasureTheory.isTightMeasureSet_iff_tendsto_measure_compl_closedBall (0 : NNReal)).mp htight
    rw [ENNReal.tendsto_atTop_zero] at htail
    obtain ⟨R, hR⟩ := htail (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    let r : ℝ := max R 0
    have hr_nonneg : 0 ≤ r := le_max_right _ _
    let C : NNReal := ⟨r + 1, add_nonneg hr_nonneg zero_le_one⟩
    -- Convert the tight size-biased tail bound into the owner cutoff estimate for UI.
    refine ⟨C, fun i ↦ ?_⟩
    have hr : R ≤ r := le_max_left _ _
    have htail_i :
        (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)
          ((Metric.closedBall (0 : NNReal) r)ᶜ) ≤ ENNReal.ofReal ε := by
      refine le_trans ?_ (hR r hr)
      exact
        le_iSup_of_le
          (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal) <|
          le_iSup_of_le ⟨i, rfl⟩ le_rfl
    calc
      eLpNorm ({ω | C ≤ ‖(X i ω : ℝ)‖₊}.indicator fun ω ↦ (X i ω : ℝ)) 1
          (P : Measure Ω) =
          ∫⁻ ω in {ω | (C : ℝ) ≤ X i ω}, (X i ω : ENNReal) ∂(P : Measure Ω) := by
            exact eLpNorm_cutoff_eq_tailIntegral (hX i) C
      _ ≤ ∫⁻ ω in {ω | r < X i ω}, (X i ω : ENNReal) ∂(P : Measure Ω) := by
            refine MeasureTheory.lintegral_mono_set ?_
            intro ω hω
            have hω' : r + 1 ≤ (X i ω : ℝ) := hω
            exact lt_of_lt_of_le (lt_add_one r) hω'
      _ = (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)
            (Set.Ioi r.toNNReal) := by
            symm
            exact sizeBiasOfUnitMeanMap_apply_Ioi P (hX i) (hmean i) r hr_nonneg
      _ = (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)
            ((Metric.closedBall (0 : NNReal) r)ᶜ) := by
            rw [compl_closedBall_zero_eq_Ioi r hr_nonneg]
      _ ≤ ENNReal.ofReal ε := htail_i
  · intro hUI
    refine
      MeasureTheory.isTightMeasureSet_of_tendsto_measure_compl_closedBall (x := (0 : NNReal)) ?_
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ∞
    · refine ⟨0, fun r hr ↦ ?_⟩
      simp [hε_top]
    · have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨C, hC⟩ :=
        hUI.spec one_ne_zero ENNReal.one_ne_top (ε := ε.toReal) hε_real
      refine ⟨(C : ℝ), fun r hr ↦ ?_⟩
      have hr_nonneg : 0 ≤ r := le_trans C.2 hr
      -- Compare the strict size-biased tail at radius `r` with the non-strict UI cutoff at `C`.
      simp only [iSup_range]
      refine iSup_le fun i ↦ ?_
      calc
        (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)
            ((Metric.closedBall (0 : NNReal) r)ᶜ) =
            (sizeBiasOfUnitMeanMap P (X i) (hX i) (hmean i) : Measure NNReal)
              (Set.Ioi r.toNNReal) := by
                rw [compl_closedBall_zero_eq_Ioi r hr_nonneg]
        _ = ∫⁻ ω in {ω | r < X i ω}, (X i ω : ENNReal) ∂(P : Measure Ω) := by
              exact sizeBiasOfUnitMeanMap_apply_Ioi P (hX i) (hmean i) r hr_nonneg
        _ ≤ ∫⁻ ω in {ω | (C : ℝ) ≤ X i ω}, (X i ω : ENNReal) ∂(P : Measure Ω) := by
              refine MeasureTheory.lintegral_mono_set ?_
              intro ω hω
              exact le_trans hr hω.le
        _ = eLpNorm ({ω | C ≤ ‖(X i ω : ℝ)‖₊}.indicator fun ω ↦ (X i ω : ℝ)) 1
              (P : Measure Ω) := by
              symm
              exact eLpNorm_cutoff_eq_tailIntegral (hX i) C
        _ ≤ ENNReal.ofReal ε.toReal := hC i
        _ ≤ ε := ENNReal.ofReal_toReal_le

end MeasureTheory.ProbabilityMeasure
