/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Homogeneous
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Equation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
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

abbrev MaximalRegularitySolutionSpace (a : ℝ) (T : ℝ) : Type _ :=
  timeH1 (TensorHs (I := I) (M := M) g r s a) T

def homModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  heatMode T i.lambda (u₀.coeff i)

def homDerivModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  heatModeDeriv T i.lambda (u₀.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
theorem homDerivModeCoeff_eq_smul
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i := by
  exact heatModeDeriv_eq_smul T i.lambda (u₀.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_homModeCoeff_sq_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (u₀.coeff i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using!
    heatMode_norm_sq_le hT (tensor_lambda_nonneg i) (u₀.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_homModeCoeff_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 2) *
        ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
  rw [mul_left_comm T]
  exact mul_le_mul_of_nonneg_left (norm_homModeCoeff_sq_le hT u₀ i)
    (tensorSobolevWeight_nonneg i _)

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 2) *
      ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (tensorSobolevWeight_nonneg i _) (sq_nonneg _))
    (weighted_homModeCoeff_le hT u₀) (u₀.weighted_summable.mul_left _)

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_homDerivModeCoeff_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a *
        ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using!
    heatModeDeriv_weighted_norm_sq_le_time hT (tensor_lambda_nonneg i) a (u₀.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homDerivModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (tensorSobolevWeight_nonneg i _) (sq_nonneg _))
    (weighted_homDerivModeCoeff_le hT u₀) (u₀.weighted_summable.mul_left _)

def maximalRegularityHomogeneousSolutionField (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 2)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i =
      homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 2) _
    (summable_homModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀) i

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homModeCoeff_Ha1 (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (summable_homModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀)
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 1))
      (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (tensorSobolevWeight_mono (I := I) (M := M) i (by linarith)) (sq_nonneg _)

def maximalRegularityHomogeneousSolutionFieldTraceScale (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 1)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀) i =
      homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 1) _
    (summable_homModeCoeff_Ha1 (I := I) (M := M) (a := a) (T := T) hT u₀) i

def maximalRegularityHomogeneousDerivField (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  timeL2OfModes (I := I) (M := M) (σ := a)
    (fun i => homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousDerivField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀) i =
      homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a) _
    (summable_homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀) i

def maximalRegularityHomogeneous (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  TimeSobolev.timeH1.mk
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) u₀)
    (maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityHomogeneous_initial
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    (maximalRegularityHomogeneous (I := I) (M := M) a T u₀).initial =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneous_trace0
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityHomogeneous (I := I) (M := M) a T u₀) =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityHomogeneous_deriv
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    (maximalRegularityHomogeneous (I := I) (M := M) a T u₀).deriv =
      maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ =
      timeScaleLaplacian (I := I) (M := M) a
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  refine timeModeCoeff_injective (I := I) (M := M) h_compact
    (fun i => ?_)
  rw [maximalRegularityHomogeneousDerivField_timeModeCoeff (I := I) (M := M) (a := a)
      (T := T) hT u₀ i,
    timeModeCoeff_timeScaleLaplacian (I := I) (M := M) (τ := a)
      (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a)
      (T := T) hT u₀ i]
  exact homDerivModeCoeff_eq_smul (I := I) (M := M) (a := a) (T := T) u₀ i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneous_timeDeriv_eq (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityHomogeneous (I := I) (M := M) a T u₀) =
      timeScaleLaplacian (I := I) (M := M) a
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  rw [TimeSobolev.timeH1.timeDeriv_apply, maximalRegularityHomogeneous_deriv (I := I) (M := M)
    (a := a) (T := T) u₀]
  exact maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (I := I) (M := M)
    (h_compact := h_compact) (a := a) (T := T) hT u₀

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_add (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT (f + f') =
      maximalRegularityDerivField (I := I) (M := M) a hT f +
        maximalRegularityDerivField (I := I) (M := M) a hT f' := by
  exact map_add (maximalRegularityDerivFieldCLM a h_compact hT) f f'

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_smul (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT (c • f) =
      c • maximalRegularityDerivField (I := I) (M := M) a hT f := by
  exact map_smul (maximalRegularityDerivFieldCLM a h_compact hT) c f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_add (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (f + f') =
      maximalRegularityOp (I := I) (M := M) a hT f +
        maximalRegularityOp (I := I) (M := M) a hT f' := by
  exact map_add (maximalRegularityOpCLM a h_compact hT) f f'

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_smul (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (c • f) =
      c • maximalRegularityOp (I := I) (M := M) a hT f := by
  exact map_smul (maximalRegularityOpCLM a h_compact hT) c f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_sub (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (f - f') =
      maximalRegularityOp (I := I) (M := M) a hT f -
        maximalRegularityOp (I := I) (M := M) a hT f' := by
  exact map_sub (maximalRegularityOpCLM a h_compact hT) f f'

def maximalRegularityDuhamelSolutionField (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionField (I := I) (M := M) a hT.le gforce

def maximalRegularityDuhamelSolutionFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT gforce

def maximalRegularityDuhamelMap (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  maximalRegularityHomogeneous (I := I) (M := M) a T u₀ +
    maximalRegularityOp (I := I) (M := M) a hT gforce

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityDuhamelMap_initial (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).initial =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.initial_add,
    maximalRegularityHomogeneous_initial (I := I) (M := M) (a := a) (T := T) u₀]
  rw [show (maximalRegularityOp (I := I) (M := M) a hT gforce).initial =
        (0 : TensorHs (I := I) (M := M) g r s a) from rfl, add_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_trace0 (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ := by
  rw [TimeSobolev.timeH1.trace0_apply]
  exact maximalRegularityDuhamelMap_initial (I := I) (M := M) (a := a) (T := T) hT u₀ gforce

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityDuhamelMap_deriv (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv =
      maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ +
        maximalRegularityDerivField (I := I) (M := M) a hT.le gforce := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.deriv_add]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_timeDeriv_eq (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
        gforce := by
  rw [TimeSobolev.timeH1.timeDeriv_apply,
    maximalRegularityDuhamelMap_deriv (I := I) (M := M) (a := a) (T := T) hT u₀ gforce]
  rw [maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (I := I) (M := M)
    (h_compact := h_compact) (a := a) (T := T) hT.le u₀]
  have hsolve := maximalRegularityOp_solves (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT gforce
  rw [maximalRegularityOp_timeDeriv (I := I) (M := M)
    (a := a) hT gforce] at hsolve
  rw [hsolve]
  rw [maximalRegularityDuhamelSolutionField, map_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_dist_le_self (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce'‖ ≤
      ‖gforce - gforce'‖ := by
  rw [maximalRegularityDuhamelMap, maximalRegularityDuhamelMap, add_sub_add_left_eq_sub,
    ← maximalRegularityOp_sub hT h_compact gforce gforce']
  exact maximalRegularityOp_norm_le_self h_compact hT _

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_dist_le (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce'‖ ≤
      2 * ‖gforce - gforce'‖ := by
  exact (maximalRegularityDuhamelMap_dist_le_self hT h_compact u₀ gforce gforce').trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_lipschitzWith_one (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    LipschitzWith 1 (fun gforce :
        timeL2 (TensorHs (I := I) (M := M) g r s a) T =>
      maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) := by
  refine LipschitzWith.of_dist_le_mul fun f f' => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact maximalRegularityDuhamelMap_dist_le_self hT h_compact u₀ f f'

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_lipschitzWith (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    LipschitzWith 2 (fun gforce :
        timeL2 (TensorHs (I := I) (M := M) g r s a) T =>
      maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) := by
  exact (maximalRegularityDuhamelMap_lipschitzWith_one hT h_compact u₀).weaken (by norm_num)

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
