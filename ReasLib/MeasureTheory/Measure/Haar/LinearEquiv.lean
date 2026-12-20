/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Linear changes of variables for additive Haar integrals -/

public section

open scoped ENNReal

open MeasureTheory

/-- An additive Haar measure is determined by one nonzero real integral.
The first measure need only be locally finite and left invariant. -/
theorem MeasureTheory.Measure.addHaar_eq_of_integral_eq
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [IsFiniteMeasureOnCompacts μ] [IsAddLeftInvariant μ]
    [ν.IsAddHaarMeasure] {f : G → ℝ} (hν : integral ν f ≠ 0)
    (h : integral μ f = integral ν f) : μ = ν := by
  rw [μ.isAddLeftInvariant_eq_smul ν] at h ⊢
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
  have hc : Measure.addHaarScalarFactor μ ν = 1 :=
    NNReal.eq <| (mul_right_cancel₀ hν (h.trans (one_mul _).symm))
  rw [hc, one_smul]

/-- Two Haar measures giving one real test function integral one coincide. -/
theorem addHaar_eq_of_integral_eq_one
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {f : G → ℝ}
    (hν : integral ν f = 1) (hμ : integral μ f = 1) : μ = ν :=
  Measure.addHaar_eq_of_integral_eq (hν.trans_ne one_ne_zero) (hμ.trans hν.symm)

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] E)

open scoped Pointwise

/-- A translated scalar dilate has the same volume factor as one centered at zero. -/
theorem addHaar_singleton_add_smul (x : E) {r : ℝ} (hr : 0 ≤ r) (s : Set E) :
    μ ({x} + r • s) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ s := by
  rw [Set.singleton_add, ← measure_preimage_add μ x,
    Set.preimage_image_eq _ (add_right_injective x), μ.addHaar_smul_of_nonneg hr]

theorem addHaar_real_singleton_add_smul (x : E) {r : ℝ} (hr : 0 ≤ r) (s : Set E) :
    μ.real ({x} + r • s) = r ^ Module.finrank ℝ E * μ.real s := by
  rw [measureReal_def, μ.addHaar_singleton_add_smul x hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

theorem map_continuousLinearEquiv_addHaar :
    μ.map e = ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ • μ := by
  rw [← abs_inv]
  exact map_linearMap_addHaar_eq_smul_addHaar μ (e.toLinearEquiv.isUnit_det'.ne_zero)

/-- Weighting the source by the absolute determinant gives a measure-preserving map. -/
theorem measurePreserving_det_smul_addHaar :
    MeasurePreserving e (ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| • μ) μ := by
  have hd : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨e.continuous.measurable, ?_⟩
  rw [Measure.map_smul _ e.continuous.aemeasurable, map_continuousLinearEquiv_addHaar, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hd),
    ENNReal.ofReal_one, one_smul]

/-- No measurability of the integrand is required for a measurable equivalence. -/
theorem integral_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    ∫ x, f (e x) ∂μ = |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ • ∫ y, f y ∂μ := by
  calc
    _ = ∫ y, f y ∂μ.map e := (e.toHomeomorph.measurableEmbedding.integral_map f).symm
    _ = _ := by rw [map_continuousLinearEquiv_addHaar, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity)]

theorem lintegral_comp_continuousLinearEquiv (f : E → ℝ≥0∞) :
    ∫⁻ x, f (e x) ∂μ =
      ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ * ∫⁻ y, f y ∂μ := by
  calc
    _ = ∫⁻ y, f y ∂μ.map e := (e.toHomeomorph.measurableEmbedding.lintegral_map f).symm
    _ = _ := by rw [map_continuousLinearEquiv_addHaar, lintegral_smul_measure, smul_eq_mul]

/-- Change variables over a set, with no measurability assumption on the set or function. -/
theorem setLIntegral_eq_det_mul_comp_continuousLinearEquiv (s : Set E) (f : E → ℝ≥0∞) :
    ∫⁻ y in s, f y ∂μ = ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| *
      ∫⁻ x in e ⁻¹' s, f (e x) ∂μ := by
  rw [← (μ.measurePreserving_det_smul_addHaar e).setLIntegral_comp_preimage_emb
    e.toHomeomorph.measurableEmbedding f s, restrict_smul, lintegral_smul_measure, smul_eq_mul]

theorem lintegral_eq_det_mul_comp_continuousLinearEquiv (f : E → ℝ≥0∞) :
    ∫⁻ y, f y ∂μ = ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| *
      ∫⁻ x, f (e x) ∂μ := by
  simpa only [Set.preimage_univ, restrict_univ] using
    μ.setLIntegral_eq_det_mul_comp_continuousLinearEquiv e Set.univ f

end MeasureTheory.Measure

namespace MeasureTheory.Measure

open Metric

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddLeftInvariant]

theorem measurePreserving_add_left_ball (x : E) (r : ℝ) :
    MeasurePreserving (x + ·) (μ.restrict (ball 0 r)) (μ.restrict (ball x r)) := by
  have h := (measurePreserving_add_left μ x).restrict_preimage
    (isOpen_ball (x := x) (ε := r)).measurableSet
  have he : (fun y => x + y) ⁻¹' ball x r = ball 0 r := by
    ext y
    simp [mem_ball, dist_eq_norm]
  rwa [he] at h

/-- Move the center of a ball to the origin. -/
theorem setIntegral_ball_add_left (f : E → F) (x : E) (r : ℝ) :
    (∫ y in ball 0 r, f (x + y) ∂μ) = ∫ y in ball x r, f y ∂μ :=
  (μ.measurePreserving_add_left_ball x r).integral_comp
    (Homeomorph.addLeft x).toMeasurableEquiv.measurableEmbedding f

end Translation

/-- Pull back an integral by an affine map with positive scalar linear part.
No measurability or regularity of the domain is needed. -/
theorem setIntegral_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (x : E) (s : Set E) {t : ℝ} (ht : 0 < t) :
    (∫ y in s, f (x + t • y) ∂μ) =
      (t ^ Module.finrank ℝ E)⁻¹ • ∫ y in (fun z => x + t • z) '' s, f y ∂μ := by
  rw [μ.setIntegral_comp_smul_of_pos (fun y => f (x + y)) _ ht]
  rw [← (measurePreserving_add_left μ x).setIntegral_image_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f]
  rw [← Set.image_image (f := fun y => t • y) (g := fun y => x + y)]
  rfl

/-- Pull an integral over a ball back to a ball about zero of a different radius. -/
theorem setIntegral_ball_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (x : E) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in ball 0 r, f (x + t • y) ∂μ) =
      (t ^ Module.finrank ℝ E)⁻¹ • ∫ y in ball x (t * r), f y ∂μ := by
  rw [μ.setIntegral_comp_smul_of_pos (fun y => f (x + y)) _ ht, smul_ball ht.ne',
    smul_zero, Real.norm_eq_abs, abs_of_pos ht, μ.setIntegral_ball_add_left]

end MeasureTheory.Measure
