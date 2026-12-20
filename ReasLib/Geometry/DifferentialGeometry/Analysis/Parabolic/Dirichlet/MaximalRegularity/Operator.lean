/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Normed.Operator.Separating
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Map
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.Synthesis

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Dirichlet
namespace MaximalRegularity

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
  (perModeConvolutionL2 perModeConvolutionDerivL2 weighted_perModeConvolutionL2_add_two_le
    weighted_perModeConvolutionL2_add_one_le norm_perModeConvolutionDerivL2_le
    weighted_perModeConvolutionL2_add_one_le_smoothingFactor heatSmoothingFactor
    heatSmoothingFactor_le heatSmoothingFactor_nonneg
    firmlyNonexpansive_perModeConvolutionDerivL2 sqrt_mul_one_add_le_two_mul_sqrt)
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs

variable {g : SmoothRiemannianMetric (I_half n) M}
variable {a : ℝ} {T : ℝ}

def solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)

def derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionDerivL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)
private theorem weighted_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 2) *
        ‖solModeCoeff (a := a) hT f i‖ ^ 2 ≤
      (1 + T) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  exact weighted_perModeConvolutionL2_add_two_le a _ (dirichletLaplacianEigenvalue_nonneg i) hT (timeModeCoeff f i)

private theorem weighted_solModeCoeff_Ha1_le_of_nonneg (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 1) *
        ‖solModeCoeff (a := a) hT f i‖ ^ 2 ≤
      Real.sqrt (T * (1 + T)) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  exact weighted_perModeConvolutionL2_add_one_le a _ (dirichletLaplacianEigenvalue_nonneg i) hT (timeModeCoeff f i)

private theorem summable_solModeCoeff_Ha1_of_nonneg (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 1) *
      ‖solModeCoeff (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i (a + 1)) (sq_nonneg _))
    (weighted_solModeCoeff_Ha1_le_of_nonneg hT f)
    ((summable_weight_mul_norm_timeModeCoeff_sq (f := f)).mul_left (Real.sqrt (T * (1 + T)) ^ 2))

private theorem summable_solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 2) *
      ‖solModeCoeff (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i (a + 2)) (sq_nonneg _))
    (weighted_solModeCoeff_le hT f)
    ((summable_weight_mul_norm_timeModeCoeff_sq (f := f)).mul_left ((1 + T) ^ 2))

private theorem weighted_derivModeCoeff_le_self (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i a *
        ‖derivModeCoeff (a := a) hT f i‖ ^ 2 ≤
      dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2 := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_perModeConvolutionDerivL2_le _ (dirichletLaplacianEigenvalue_nonneg i) hT (timeModeCoeff f i)) _)
    (dirichletSobolevWeight_nonneg i a)

private theorem summable_derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i a *
      ‖derivModeCoeff (a := a) hT f i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i a) (sq_nonneg _))
    (weighted_derivModeCoeff_le_self hT f)
    (summable_weight_mul_norm_timeModeCoeff_sq (f := f))

def maximalRegularityDerivField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g a) T :=
  timeL2OfModes
    (fun i => derivModeCoeff (a := a) hT f i)

theorem maximalRegularityDerivField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularityDerivField a hT f) i =
      derivModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_derivModeCoeff (a := a) hT f) i

def maximalRegularitySolField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 2)) T :=
  timeL2OfModes
    (fun i => solModeCoeff (a := a) hT f i)

theorem maximalRegularitySolField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolField a hT f) i =
      solModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_solModeCoeff (a := a) hT f) i

def maximalRegularitySolFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 1)) T :=
  timeL2OfModes (σ := a + 1)
    (fun i => solModeCoeff (a := a) hT.le f i)

theorem maximalRegularitySolFieldHa1_timeModeCoeff_of_pos (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolFieldHa1 a hT f) i =
      solModeCoeff (a := a) hT.le f i :=
  timeL2OfModes_timeModeCoeff (σ := a + 1) _
    (summable_solModeCoeff_Ha1_of_nonneg (a := a) hT.le
      f) i

@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolFieldHa1_timeModeCoeff (hT : 0 < T)
    (_hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolFieldHa1 a hT f) i =
      solModeCoeff (a := a) hT.le f i :=
  maximalRegularitySolFieldHa1_timeModeCoeff_of_pos hT f i

theorem maximalRegularitySolFieldHa1_norm_le_smoothingFactor
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 a hT f‖ ≤
      Real.sqrt (heatSmoothingFactor T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (C := Real.sqrt (heatSmoothingFactor T))
    (by positivity) _ f (fun i => ?_)
  rw [maximalRegularitySolFieldHa1_timeModeCoeff_of_pos hT f i]
  rw [Real.sq_sqrt (heatSmoothingFactor_nonneg hT.le)]
  exact weighted_perModeConvolutionL2_add_one_le_smoothingFactor a _
    (dirichletLaplacianEigenvalue_nonneg i) hT.le (timeModeCoeff f i)

theorem maximalRegularitySolFieldHa1_norm_le_of_pos
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 a hT f‖ ≤
      Real.sqrt (T * (1 + T)) * ‖f‖ := by
  exact (maximalRegularitySolFieldHa1_norm_le_smoothingFactor hT f).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (by linarith [heatSmoothingFactor_le hT.le, heatSmoothingFactor_nonneg hT.le]))
      (norm_nonneg _))

theorem maximalRegularitySolFieldHa1_norm_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 a hT f‖ ≤
      2 * Real.sqrt T * ‖f‖ := by
  exact (maximalRegularitySolFieldHa1_norm_le_of_pos hT f).trans
    (mul_le_mul_of_nonneg_right (sqrt_mul_one_add_le_two_mul_sqrt hT.le hT1) (norm_nonneg _))

def maximalRegularityOp (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeH1 (DirichletHs g a) T :=
  TimeSobolev.timeH1.mk (0 : DirichletHs g a)
    (maximalRegularityDerivField a hT.le f)

theorem maximalRegularityOp_timeDeriv
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp a hT f) =
      maximalRegularityDerivField a hT.le f :=
  rfl

theorem maximalRegularityOp_trace0 (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp a hT f) = 0 :=
  rfl

theorem maximalRegularityOp_norm_Ha2_le_of_nonneg
    (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField a hT f‖ ≤
      (1 + T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (b := a + 2)
    (C := 1 + T) (by linarith [hT]) _ f (fun i => ?_)
  rw [maximalRegularitySolField_timeModeCoeff
    (a := a) hT f i]
  exact weighted_solModeCoeff_le (a := a) hT f i

theorem maximalRegularityOp_norm_Ha2_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField a hT.le f‖ ≤
      (1 + T) * ‖f‖ := by
  exact maximalRegularityOp_norm_Ha2_le_of_nonneg hT.le f

theorem maximalRegularityDerivField_firmlyNonexpansive
    (hT : 0 ≤ T) :
    SubtypeFirmness.FirmlyNonexpansive (maximalRegularityDerivField (g := g) a hT) := by
  refine SubtypeFirmness.FirmlyNonexpansive.of_hasSum
    (fun i => dirichletSobolevWeight_nonneg i a)
    (fun i => (dirichletHsCoeffL (a := a) i).compLpL 2 (timeMeasure T))
    (fun f => hasSum_weight_mul_norm_timeModeCoeff_sq (f := f))
    (fun i => firmlyNonexpansive_perModeConvolutionDerivL2 _ (dirichletLaplacianEigenvalue_nonneg i) hT)
    (fun f i => maximalRegularityDerivField_timeModeCoeff hT f i)

theorem maximalRegularityDerivField_zero
    (hT : 0 ≤ T) :
    maximalRegularityDerivField a hT (0 : timeL2 (DirichletHs g a) T) = 0 := by
  refine timeModeCoeff_injective fun i => ?_
  rw [maximalRegularityDerivField_timeModeCoeff hT 0 i]
  simp only [derivModeCoeff, timeModeCoeff, map_zero]

theorem maximalRegularityOp_norm_deriv_le_self
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField a hT.le f‖ ≤
      ‖f‖ := by
  exact (maximalRegularityDerivField_firmlyNonexpansive hT.le).norm_le
    (maximalRegularityDerivField_zero hT.le) f

theorem maximalRegularityOp_norm_deriv_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField a hT.le f‖ ≤
      2 * ‖f‖ := by
  exact (maximalRegularityOp_norm_deriv_le_self hT f).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem maximalRegularityOp_norm_le_self
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ ≤ ‖f‖ := by
  rw [maximalRegularityOp, timeH1.norm_mk_zero_left]
  exact maximalRegularityOp_norm_deriv_le_self hT f

theorem maximalRegularityOp_energy_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ ^ 2 +
      ‖maximalRegularityDerivField a hT.le f - f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [maximalRegularityOp, timeH1.norm_mk_zero_left]
  simpa only [sub_zero] using
    (maximalRegularityDerivField_firmlyNonexpansive hT.le).norm_sq_add_residual_le
      (x := f) (maximalRegularityDerivField_zero hT.le)

theorem maximalRegularityOp_norm_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ ≤ 2 * ‖f‖ := by
  exact (maximalRegularityOp_norm_le_self hT f).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

def maximalRegularityDerivFieldCLM (a : ℝ)
    (hT : 0 ≤ T) : timeL2 (DirichletHs g a) T →L[ℝ] timeL2 (DirichletHs g a) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularityDerivField a hT)
    (fun i => (dirichletHsCoeffL (a := a) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h)
    (fun i => (perModeConvolutionDerivL2 _ (dirichletLaplacianEigenvalue_nonneg i) hT).comp
      ((dirichletHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularityDerivField_timeModeCoeff hT f i)
    1 (fun f => by
      rw [one_mul]
      exact (maximalRegularityDerivField_firmlyNonexpansive hT).norm_le
        (maximalRegularityDerivField_zero hT) f)

def maximalRegularitySolFieldCLM (a : ℝ)
    (hT : 0 ≤ T) : timeL2 (DirichletHs g a) T →L[ℝ] timeL2 (DirichletHs g (a + 2)) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularitySolField a hT)
    (fun i => (dirichletHsCoeffL (a := (a + 2)) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h)
    (fun i => (perModeConvolutionL2 _ (dirichletLaplacianEigenvalue_nonneg i) hT).comp
      ((dirichletHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularitySolField_timeModeCoeff hT f i)
    (1 + T) (maximalRegularityOp_norm_Ha2_le_of_nonneg hT)

def maximalRegularitySolFieldHa1CLM (a : ℝ)
    (hT : 0 < T) : timeL2 (DirichletHs g a) T →L[ℝ] timeL2 (DirichletHs g (a + 1)) T :=
  ContinuousLinearMap.ofSeparating (maximalRegularitySolFieldHa1 a hT)
    (fun i => (dirichletHsCoeffL (a := (a + 1)) i).compLpL 2 (timeMeasure T))
    (fun h => timeModeCoeff_injective h)
    (fun i => (perModeConvolutionL2 _ (dirichletLaplacianEigenvalue_nonneg i) hT.le).comp
      ((dirichletHsCoeffL (a := a) i).compLpL 2 (timeMeasure T)))
    (fun f i => maximalRegularitySolFieldHa1_timeModeCoeff_of_pos hT f i)
    (Real.sqrt (heatSmoothingFactor T)) (maximalRegularitySolFieldHa1_norm_le_smoothingFactor hT)

theorem maximalRegularitySolFieldHa1CLM_norm_le (a : ℝ)
    (hT : 0 < T) :
    ‖maximalRegularitySolFieldHa1CLM (g := g) a hT‖ ≤ Real.sqrt (heatSmoothingFactor T) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (maximalRegularitySolFieldHa1_norm_le_smoothingFactor hT)

def maximalRegularityOpCLM (a : ℝ)
    (hT : 0 < T) : timeL2 (DirichletHs g a) T →L[ℝ] timeH1 (DirichletHs g a) T :=
  timeH1.ofDeriv.toContinuousLinearMap.comp (maximalRegularityDerivFieldCLM a hT.le)

theorem norm_maximalRegularityOpCLM_le
    (hT : 0 < T) : ‖maximalRegularityOpCLM (g := g) a hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact maximalRegularityOp_norm_le_self hT f

@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolFieldHa1_add (hT : 0 < T) (_hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f + f') =
      maximalRegularitySolFieldHa1 a hT f +
        maximalRegularitySolFieldHa1 a hT f' := by
  exact map_add (maximalRegularitySolFieldHa1CLM a hT) f f'

@[deprecated_arg hT1 _hT1 (since := "2026-12-15")]
theorem maximalRegularitySolFieldHa1_sub (hT : 0 < T) (_hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f - f') =
      maximalRegularitySolFieldHa1 a hT f -
        maximalRegularitySolFieldHa1 a hT f' := by
  exact map_sub (maximalRegularitySolFieldHa1CLM a hT) f f'

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
