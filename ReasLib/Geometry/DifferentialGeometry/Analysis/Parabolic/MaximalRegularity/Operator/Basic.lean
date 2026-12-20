/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Normed.Operator.Separating
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Map
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Synthesis
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

def solutionModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  perModeConvolutionL2 (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

def derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  perModeConvolutionDerivL2 (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  exact norm_perModeConvolutionL2Fun_le _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorEigenIdx.lambda (I := I) (M := M) i *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  exact lambda_mul_norm_perModeConvolutionL2_le _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem one_add_lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      (1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  exact one_add_lambda_mul_norm_perModeConvolutionL2_le _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem sqrt_lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Real.sqrt (TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  exact sqrt_lambda_mul_norm_perModeConvolutionL2_le _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem one_add_lambda_sqrt_mul_norm_solutionModeCoeff_le (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (1 / 2 : ℝ) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ≤
      2 * Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  rw [← Real.sqrt_eq_rpow]
  exact (sqrt_one_add_lambda_mul_norm_perModeConvolutionL2_le _ (tensor_lambda_nonneg i) hT.le
    (timeModeCoeff f i)).trans (mul_le_mul_of_nonneg_right
      (sqrt_mul_one_add_le_two_mul_sqrt hT.le hT1) (norm_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      2 * ‖timeModeCoeff (I := I) (M := M) f i‖ :=
  perModeConvolutionDerivL2_sq_le (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 2) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      (1 + T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  exact weighted_perModeConvolutionL2_add_two_le a _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_solutionModeCoeff_Ha1_le_of_nonneg (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      Real.sqrt (T * (1 + T)) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  exact weighted_perModeConvolutionL2_add_one_le a _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_solutionModeCoeff_Ha1_le (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ^ 2 ≤
      (2 * Real.sqrt T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  exact (weighted_solutionModeCoeff_Ha1_le_of_nonneg hT.le f i).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_mul_one_add_le_two_mul_sqrt hT.le hT1) _)
      (mul_nonneg (tensorSobolevWeight_nonneg i a) (sq_nonneg _)))

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_solutionModeCoeff_Ha1_of_nonneg (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (tensorSobolevWeight_nonneg i (a + 1)) (sq_nonneg _))
    (weighted_solutionModeCoeff_Ha1_le_of_nonneg hT f)
    ((summable_weight_mul_norm_timeModeCoeff_sq h_compact (f := f)).mul_left (Real.sqrt (T * (1 + T)) ^ 2))

omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem summable_solutionModeCoeff_Ha1 (hT : 0 < T) (_hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ^ 2) := by
  exact summable_solutionModeCoeff_Ha1_of_nonneg hT.le h_compact f

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_solutionModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 2) *
      ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (tensorSobolevWeight_nonneg i (a + 2)) (sq_nonneg _))
    (weighted_solutionModeCoeff_le hT f)
    ((summable_weight_mul_norm_timeModeCoeff_sq h_compact (f := f)).mul_left ((1 + T) ^ 2))

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_derivModeCoeff_le_self (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a *
        ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_perModeConvolutionDerivL2_le _ (tensor_lambda_nonneg i) hT (timeModeCoeff f i)) _)
    (tensorSobolevWeight_nonneg i a)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a *
        ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      2 ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  exact (weighted_derivModeCoeff_le_self hT f i).trans
    (le_mul_of_one_le_left (mul_nonneg (tensorSobolevWeight_nonneg i a) (sq_nonneg _)) (by norm_num))

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_derivModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (tensorSobolevWeight_nonneg i a) (sq_nonneg _))
    (weighted_derivModeCoeff_le_self hT f)
    (summable_weight_mul_norm_timeModeCoeff_sq h_compact (f := f))

def maximalRegularityDerivField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  timeL2OfModes (I := I) (M := M)
    (fun i => derivModeCoeff (I := I) (M := M) (a := a) hT f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_timeModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityDerivField (I := I) (M := M) a hT f) i =
      derivModeCoeff (I := I) (M := M) (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) _
    (summable_derivModeCoeff (I := I) (M := M) (a := a) hT h_compact f) i

def maximalRegularitySolutionField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  timeL2OfModes (I := I) (M := M)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionField_timeModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) _
    (summable_solutionModeCoeff (I := I) (M := M) (a := a) hT h_compact f) i

def maximalRegularitySolutionFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 1)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_timeModeCoeff_of_pos (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 1) _
    (summable_solutionModeCoeff_Ha1_of_nonneg (I := I) (M := M) (a := a) hT.le
      h_compact f) i

omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolutionFieldHa1_timeModeCoeff (hT : 0 < T)
    (_hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i :=
  maximalRegularitySolutionFieldHa1_timeModeCoeff_of_pos hT h_compact f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_norm_le_smoothingFactor
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f‖ ≤
      Real.sqrt (heatSmoothingFactor T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le h_compact (C := Real.sqrt (heatSmoothingFactor T))
    (by positivity) _ f (fun i => ?_)
  rw [maximalRegularitySolutionFieldHa1_timeModeCoeff_of_pos hT h_compact f i]
  rw [Real.sq_sqrt (heatSmoothingFactor_nonneg hT.le)]
  exact weighted_perModeConvolutionL2_add_one_le_smoothingFactor a _
    (tensor_lambda_nonneg i) hT.le (timeModeCoeff f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_norm_le_of_pos
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f‖ ≤
      Real.sqrt (T * (1 + T)) * ‖f‖ := by
  exact (maximalRegularitySolutionFieldHa1_norm_le_smoothingFactor h_compact hT f).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (by linarith [heatSmoothingFactor_le hT.le, heatSmoothingFactor_nonneg hT.le]))
      (norm_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f‖ ≤
      2 * Real.sqrt T * ‖f‖ := by
  exact (maximalRegularitySolutionFieldHa1_norm_le_of_pos h_compact hT f).trans
    (mul_le_mul_of_nonneg_right (sqrt_mul_one_add_le_two_mul_sqrt hT.le hT1) (norm_nonneg _))

def maximalRegularityOp (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeH1 (TensorHs (I := I) (M := M) g r s a) T :=
  TimeSobolev.timeH1.mk (0 : TensorHs (I := I) (M := M) g r s a)
    (maximalRegularityDerivField (I := I) (M := M) a hT.le f)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_trace0_eq
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      0 :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_timeDeriv
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      maximalRegularityDerivField (I := I) (M := M) a hT.le f :=
  rfl

alias maximalRegularityOp_trace0 := _root_.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.maximalRegularityOp_trace0_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_Ha2_le_of_nonneg
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionField (I := I) (M := M) a hT f‖ ≤
      (1 + T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M) (b := a + 2)
    h_compact (C := 1 + T) (by linarith [hT]) _ f (fun i => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT f i]
  exact weighted_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_Ha2_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionField (I := I) (M := M) a hT.le f‖ ≤
      (1 + T) * ‖f‖ := by
  exact maximalRegularityOp_norm_Ha2_le_of_nonneg h_compact hT.le f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_firmlyNonexpansive
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 ≤ T) :
    SubtypeFirmness.FirmlyNonexpansive (maximalRegularityDerivField (I := I) (M := M) (g := g) (r := r) (s := s) a hT) := by
  refine SubtypeFirmness.FirmlyNonexpansive.of_hasSum
    (fun i => tensorSobolevWeight_nonneg i a)
    (fun i => (tensorHsCoeffL (a := a) i).compLpL 2 (timeMeasure T))
    (fun f => hasSum_weight_mul_norm_timeModeCoeff_sq h_compact (f := f))
    (fun i => firmlyNonexpansive_perModeConvolutionDerivL2 _ (tensor_lambda_nonneg i) hT)
    (fun f i => maximalRegularityDerivField_timeModeCoeff hT h_compact f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_zero
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 ≤ T) :
    maximalRegularityDerivField a hT (0 : timeL2 (TensorHs g r s a) T) = 0 := by
  refine timeModeCoeff_injective h_compact fun i => ?_
  rw [maximalRegularityDerivField_timeModeCoeff hT h_compact 0 i]
  simp only [derivModeCoeff, timeModeCoeff, map_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_deriv_le_self
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDerivField (I := I) (M := M) a hT.le f‖ ≤
      ‖f‖ := by
  exact (maximalRegularityDerivField_firmlyNonexpansive h_compact hT.le).norm_le
    (maximalRegularityDerivField_zero h_compact hT.le) f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_deriv_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDerivField (I := I) (M := M) a hT.le f‖ ≤
      2 * ‖f‖ := by
  exact (maximalRegularityOp_norm_deriv_le_self h_compact hT f).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_le_self
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityOp (I := I) (M := M) a hT f‖ ≤ ‖f‖ := by
  rw [maximalRegularityOp, timeH1.norm_mk_zero_left]
  exact maximalRegularityOp_norm_deriv_le_self h_compact hT f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_energy_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityOp (I := I) (M := M) a hT f‖ ^ 2 +
      ‖maximalRegularityDerivField a hT.le f - f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [maximalRegularityOp, timeH1.norm_mk_zero_left]
  simpa only [sub_zero] using
    (maximalRegularityDerivField_firmlyNonexpansive h_compact hT.le).norm_sq_add_residual_le
      (x := f) (maximalRegularityDerivField_zero h_compact hT.le)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityOp (I := I) (M := M) a hT f‖ ≤ 2 * ‖f‖ := by
  exact (maximalRegularityOp_norm_le_self h_compact hT f).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

def maximalRegularityDerivFieldCLM (a : ℝ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 ≤ T) : timeL2 (TensorHs g r s a) T →L[ℝ] timeL2 (TensorHs g r s a) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularityDerivField a hT)
    (fun i => (tensorHsCoeffL (a := a) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h_compact h)
    (fun i => (perModeConvolutionDerivL2 _ (tensor_lambda_nonneg i) hT).comp
      ((tensorHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularityDerivField_timeModeCoeff hT h_compact f i)
    1 (fun f => by
      rw [one_mul]
      exact (maximalRegularityDerivField_firmlyNonexpansive h_compact hT).norm_le
        (maximalRegularityDerivField_zero h_compact hT) f)

def maximalRegularitySolutionFieldCLM (a : ℝ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 ≤ T) : timeL2 (TensorHs g r s a) T →L[ℝ] timeL2 (TensorHs g r s (a + 2)) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularitySolutionField a hT)
    (fun i => (tensorHsCoeffL (a := (a + 2)) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h_compact h)
    (fun i => (perModeConvolutionL2 _ (tensor_lambda_nonneg i) hT).comp
      ((tensorHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularitySolutionField_timeModeCoeff hT h_compact f i)
    (1 + T) (maximalRegularityOp_norm_Ha2_le_of_nonneg h_compact hT)

def maximalRegularitySolutionFieldHa1CLM (a : ℝ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) : timeL2 (TensorHs g r s a) T →L[ℝ] timeL2 (TensorHs g r s (a + 1)) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularitySolutionFieldHa1 a hT)
    (fun i => (tensorHsCoeffL (a := (a + 1)) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h_compact h)
    (fun i => (perModeConvolutionL2 _ (tensor_lambda_nonneg i) hT.le).comp
      ((tensorHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularitySolutionFieldHa1_timeModeCoeff_of_pos hT h_compact f i)
    (Real.sqrt (heatSmoothingFactor T)) (maximalRegularitySolutionFieldHa1_norm_le_smoothingFactor h_compact hT)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1CLM_norm_le (a : ℝ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (hT : 0 < T) :
    ‖maximalRegularitySolutionFieldHa1CLM a h_compact hT‖ ≤ Real.sqrt (heatSmoothingFactor T) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (maximalRegularitySolutionFieldHa1_norm_le_smoothingFactor h_compact hT)

def maximalRegularityOpCLM (a : ℝ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) : timeL2 (TensorHs g r s a) T →L[ℝ] timeH1 (TensorHs g r s a) T :=
  timeH1.ofDeriv.toContinuousLinearMap.comp (maximalRegularityDerivFieldCLM a h_compact hT.le)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_maximalRegularityOpCLM_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) : ‖maximalRegularityOpCLM (g := g) (r := r) (s := s) a h_compact hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact maximalRegularityOp_norm_le_self h_compact hT f

omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolutionFieldHa1_add (hT : 0 < T) (_hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT (f + f') =
      maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f +
        maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f' := by
  exact map_add (maximalRegularitySolutionFieldHa1CLM a h_compact hT) f f'

omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolutionFieldHa1_sub (hT : 0 < T) (_hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT (f - f') =
      maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f -
        maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f' := by
  exact map_sub (maximalRegularitySolutionFieldHa1CLM a h_compact hT) f f'

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
