/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.PointwiseSpectralCoordinates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

variable {g₀ : SmoothRiemannianMetric I M}

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_perModeConvolution_endpoint_le (F : timeL2 (TensorHs g₀ r s a) T)
    (i : TensorEigenIdx g₀ r s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tensorSobolevWeight i (a + 1) * perModeConvolution i.lambda (timeModeCoeff F i) t ^ 2 ≤
      heatTraceFactor t * (tensorSobolevWeight i a * ‖timeModeCoeff F i‖ ^ 2) := by
  apply Real.rpow_add_mul_sq_le (by have := tensor_lambda_nonneg i; positivity)
  rw [Real.rpow_one]
  exact one_add_lambda_mul_perModeConvolution_sq_le_timeL2 _ (tensor_lambda_nonneg i) _ ht

theorem maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le_traceFactor
    {a : ℝ} {T : ℝ} (hT : 0 < T)
    (F : timeL2 (TensorHs (I := I) (M := M) g₀ r s a) T) :
    ∀ᵐ t ∂(timeMeasure T),
      ‖(timeL2Inclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
            (0 : TensorHs (I := I) (M := M) g₀ r s (a + 2)) F)) t‖ ≤
        Real.sqrt (heatTraceFactor t) * ‖F‖ := by
  classical
  have h_compact :=
    DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
      (I := I) (M := M) g₀ r s
  have := countable_tensorEigenIdx (I := I) (M := M)
    (g := g₀) (r := r) (s := s) h_compact
  set field := maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
    (0 : TensorHs (I := I) (M := M) g₀ r s (a + 2)) F with hfield_def
  set inclField := timeL2Inclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
    (show a + 1 ≤ a + 2 by linarith) field with hinclField_def
  have hincl_coeFn :
      ⇑inclField =ᵐ[timeMeasure T]
        fun t => tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith) (field t) :=
    (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
      (show a + 1 ≤ a + 2 by linarith)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) field
  have hcoeff_ae : ∀ i : TensorEigenIdx (I := I) (M := M) g₀ r s,
      (fun t => (field t).coeff i) =ᵐ[timeMeasure T]
        fun t => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) F i) u) t :=
    fun i => timeModeCoeff_eq_perModeConvolution_forcing (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT F i
  have hcoeff_all : ∀ᵐ t ∂(timeMeasure T),
      ∀ i : TensorEigenIdx (I := I) (M := M) g₀ r s,
        (field t).coeff i =
          perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) F i) u) t :=
    (MeasureTheory.ae_all_iff).2 hcoeff_ae
  filter_upwards [hincl_coeFn, hcoeff_all, ae_restrict_mem measurableSet_Icc]
    with t htincl htcoeff htmem
  have htmem' : t ∈ Icc 0 T := htmem
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (heatTraceFactor_nonneg htmem'.1), htincl]
  refine hasSum_le (fun i => ?_)
    ((TensorHs.coordinates (g := g₀) (r := r) (s := s) (σ := a + 1)).hasSum_sq
      TensorHs.norm_sq_eq_tsum _)
    ((hasSum_weight_mul_norm_timeModeCoeff_sq h_compact (f := F)).mul_left _)
  change tensorSobolevWeight i (a + 1) *
    (tensorHsInclusion (by linarith : a + 1 ≤ a + 2) (field t)).coeff i ^ 2 ≤ _
  rw [tensorHsInclusion_coeff_apply, htcoeff i]
  exact weighted_perModeConvolution_endpoint_le F i htmem'

theorem maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le
    {a : ℝ} {T : ℝ} (hT : 0 < T)
    (F : timeL2 (TensorHs (I := I) (M := M) g₀ r s a) T) :
    ∀ᵐ t ∂(timeMeasure T),
      ‖(timeL2Inclusion (I := I) (M := M) (g := g₀) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
            (0 : TensorHs (I := I) (M := M) g₀ r s (a + 2)) F)) t‖ ≤
        Real.sqrt (1 + T) * ‖F‖ := by
  filter_upwards [maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le_traceFactor
    hT F, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hm
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    ((heatTraceFactor_mono hm.2).trans (by linarith [heatTraceFactor_le_add_half hT.le])))
    (norm_nonneg _))


end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry
