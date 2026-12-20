/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Homogeneous
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.OperatorEquation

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
  (heatMode heatModeDeriv heatModeDeriv_eq_smul heatMode_norm_sq_le
    heatTraceFactor heatMode_weighted_norm_sq_le_traceFactor heatModeDeriv_weighted_norm_sq_le)
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs

variable {g : SmoothRiemannianMetric (I_half n) M}
variable {a T : ℝ}

abbrev MaximalRegularitySolutionSpace (a : ℝ) (T : ℝ) : Type _ :=
  timeH1 (DirichletHs g a) T

def homogeneousModeCoeff
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  heatMode T (dirichletLaplacianEigenvalue i) (u₀.coeff i)

def homogeneousDerivModeCoeff
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  heatModeDeriv T (dirichletLaplacianEigenvalue i) (u₀.coeff i)

theorem homogeneousDerivModeCoeff_eq_smul
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    homogeneousDerivModeCoeff (a := a) (T := T) u₀ i =
      (-dirichletLaplacianEigenvalue i) •
        homogeneousModeCoeff (a := a) (T := T) u₀ i := by
  exact heatModeDeriv_eq_smul T (dirichletLaplacianEigenvalue i) (u₀.coeff i)

private theorem weighted_homogeneousModeCoeff_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 2) *
        ‖homogeneousModeCoeff (a := a) (T := T) u₀ i‖ ^ 2 ≤
      heatTraceFactor T *
        (dirichletSobolevWeight i (a + 1) * (u₀.coeff i) ^ 2) := by
  rw [show a + 2 = a + 1 + 1 by ring]
  simpa only [Real.norm_eq_abs, sq_abs] using!
    heatMode_weighted_norm_sq_le_traceFactor hT (dirichletLaplacianEigenvalue_nonneg i) (a + 1) (u₀.coeff i)

private theorem weighted_homogeneousDerivModeCoeff_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i a *
        ‖homogeneousDerivModeCoeff (a := a) (T := T) u₀ i‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        (dirichletSobolevWeight i (a + 1) * (u₀.coeff i) ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using!
    heatModeDeriv_weighted_norm_sq_le hT (dirichletLaplacianEigenvalue_nonneg i) a (u₀.coeff i)

private theorem summable_homogeneousModeCoeff (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    Summable (fun i => dirichletSobolevWeight i (a + 2) *
      ‖homogeneousModeCoeff (a := a) (T := T) u₀ i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i _) (sq_nonneg _))
    (weighted_homogeneousModeCoeff_le hT u₀) (u₀.weighted_summable.mul_left _)

private theorem weighted_homogeneousModeCoeff_Ha1_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 1) *
        ‖homogeneousModeCoeff (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (dirichletSobolevWeight i (a + 1) * (u₀.coeff i) ^ 2) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (dirichletSobolevWeight_nonneg i _)
  simpa only [Real.norm_eq_abs, sq_abs] using!
    heatMode_norm_sq_le hT (dirichletLaplacianEigenvalue_nonneg i) (u₀.coeff i)

private theorem summable_homogeneousModeCoeff_Ha1 (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    Summable (fun i => dirichletSobolevWeight i (a + 1) *
      ‖homogeneousModeCoeff (a := a) (T := T) u₀ i‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i _) (sq_nonneg _))
    (weighted_homogeneousModeCoeff_Ha1_le hT u₀) (u₀.weighted_summable.mul_left T)

private theorem summable_homogeneousDerivModeCoeff (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    Summable (fun i => dirichletSobolevWeight i a *
      ‖homogeneousDerivModeCoeff (a := a) (T := T) u₀ i‖ ^ 2) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i _) (sq_nonneg _))
    (weighted_homogeneousDerivModeCoeff_le hT u₀) (u₀.weighted_summable.mul_left _)

def maximalRegularityHomogeneousSolField (a : ℝ) (T : ℝ)
    (u₀ : DirichletHs g (a + 1)) :
    timeL2 (DirichletHs g (a + 2)) T :=
  timeL2OfModes (fun i => homogeneousModeCoeff (a := a) (T := T) u₀ i)

theorem maximalRegularityHomogeneousSolField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff (maximalRegularityHomogeneousSolField a T u₀) i =
      homogeneousModeCoeff (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff _ (summable_homogeneousModeCoeff hT u₀) i

def maximalRegularityHomogeneousSolFieldHa1 (a : ℝ) (T : ℝ)
    (u₀ : DirichletHs g (a + 1)) :
    timeL2 (DirichletHs g (a + 1)) T :=
  timeL2OfModes (fun i => homogeneousModeCoeff (a := a) (T := T) u₀ i)

theorem maximalRegularityHomogeneousSolFieldHa1_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff (maximalRegularityHomogeneousSolFieldHa1 a T u₀) i =
      homogeneousModeCoeff (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff _
    (summable_homogeneousModeCoeff_Ha1 hT u₀) i

def maximalRegularityHomogeneousDerivField (a : ℝ) (T : ℝ)
    (u₀ : DirichletHs g (a + 1)) :
    timeL2 (DirichletHs g a) T :=
  timeL2OfModes
    (fun i => homogeneousDerivModeCoeff (a := a) (T := T) u₀ i)

theorem maximalRegularityHomogeneousDerivField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1))
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff (maximalRegularityHomogeneousDerivField a T u₀) i =
      homogeneousDerivModeCoeff (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff _
    (summable_homogeneousDerivModeCoeff hT u₀) i

theorem maximalRegularityHomogeneousSolField_norm_sq_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    ‖maximalRegularityHomogeneousSolField a T u₀‖ ^ 2 ≤ heatTraceFactor T * ‖u₀‖ ^ 2 := by
  rw [DirichletHs.norm_sq_eq_tsum u₀]
  refine hasSum_le (fun i => ?_)
    (hasSum_weight_mul_norm_timeModeCoeff_sq (f := maximalRegularityHomogeneousSolField a T u₀))
    (u₀.weighted_summable.hasSum.mul_left _)
  rw [maximalRegularityHomogeneousSolField_timeModeCoeff hT]
  exact weighted_homogeneousModeCoeff_le hT u₀ i

theorem maximalRegularityHomogeneousDerivField_norm_sq_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    ‖maximalRegularityHomogeneousDerivField a T u₀‖ ^ 2 ≤ 1 / 2 * ‖u₀‖ ^ 2 := by
  rw [DirichletHs.norm_sq_eq_tsum u₀]
  refine hasSum_le (fun i => ?_)
    (hasSum_weight_mul_norm_timeModeCoeff_sq (f := maximalRegularityHomogeneousDerivField a T u₀))
    (u₀.weighted_summable.hasSum.mul_left _)
  rw [maximalRegularityHomogeneousDerivField_timeModeCoeff hT]
  exact weighted_homogeneousDerivModeCoeff_le hT u₀ i

theorem maximalRegularityHomogeneousSolFieldHa1_norm_sq_le (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    ‖maximalRegularityHomogeneousSolFieldHa1 a T u₀‖ ^ 2 ≤ T * ‖u₀‖ ^ 2 := by
  rw [DirichletHs.norm_sq_eq_tsum u₀]
  refine hasSum_le (fun i => ?_)
    (hasSum_weight_mul_norm_timeModeCoeff_sq (f := maximalRegularityHomogeneousSolFieldHa1 a T u₀))
    (u₀.weighted_summable.hasSum.mul_left _)
  rw [maximalRegularityHomogeneousSolFieldHa1_timeModeCoeff hT]
  exact weighted_homogeneousModeCoeff_Ha1_le hT u₀ i

def maximalRegularityHomogeneous (a : ℝ) (T : ℝ)
    (u₀ : DirichletHs g (a + 1)) :
    MaximalRegularitySolutionSpace (g := g) a T :=
  TimeSobolev.timeH1.mk
    (dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀)
    (maximalRegularityHomogeneousDerivField a T u₀)

@[simp] theorem maximalRegularityHomogeneous_init
    (u₀ : DirichletHs g (a + 1)) :
    (maximalRegularityHomogeneous a T u₀).initial =
      dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀ :=
  rfl

theorem maximalRegularityHomogeneous_trace0
    (u₀ : DirichletHs g (a + 1)) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityHomogeneous a T u₀) =
      dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀ :=
  rfl

@[simp] theorem maximalRegularityHomogeneous_deriv
    (u₀ : DirichletHs g (a + 1)) :
    (maximalRegularityHomogeneous a T u₀).deriv =
      maximalRegularityHomogeneousDerivField a T u₀ :=
  rfl

theorem maximalRegularityHomogeneousDerivField_eq_laplacian (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    maximalRegularityHomogeneousDerivField a T u₀ =
      timeDirichletHsLaplacian g a
        (maximalRegularityHomogeneousSolField a T u₀) := by
  refine timeModeCoeff_injective (fun i => ?_)
  rw [maximalRegularityHomogeneousDerivField_timeModeCoeff hT u₀ i,
    timeModeCoeff_timeDirichletHsLaplacian
      (maximalRegularityHomogeneousSolField a T u₀) i,
    maximalRegularityHomogeneousSolField_timeModeCoeff hT u₀ i]
  exact homogeneousDerivModeCoeff_eq_smul u₀ i

theorem maximalRegularityHomogeneous_timeDeriv_eq (hT : 0 ≤ T)
    (u₀ : DirichletHs g (a + 1)) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityHomogeneous a T u₀) =
      timeDirichletHsLaplacian g a
        (maximalRegularityHomogeneousSolField a T u₀) := by
  rw [TimeSobolev.timeH1.timeDeriv_apply,
    maximalRegularityHomogeneous_deriv]
  exact maximalRegularityHomogeneousDerivField_eq_laplacian hT u₀

theorem maximalRegularityDerivField_add (hT : 0 ≤ T)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularityDerivField a hT (f + f') =
      maximalRegularityDerivField a hT f +
        maximalRegularityDerivField a hT f' := by
  exact map_add (maximalRegularityDerivFieldCLM a hT) f f'

theorem maximalRegularityOp_add (hT : 0 < T)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularityOp a hT (f + f') =
      maximalRegularityOp a hT f + maximalRegularityOp a hT f' := by
  exact map_add (maximalRegularityOpCLM a hT) f f'

theorem maximalRegularityOp_sub (hT : 0 < T)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularityOp a hT (f - f') =
      maximalRegularityOp a hT f - maximalRegularityOp a hT f' := by
  exact map_sub (maximalRegularityOpCLM a hT) f f'

theorem maximalRegularitySolField_add (hT : 0 ≤ T)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolField a hT (f + f') =
      maximalRegularitySolField a hT f +
        maximalRegularitySolField a hT f' := by
  exact map_add (maximalRegularitySolFieldCLM a hT) f f'

theorem maximalRegularitySolField_sub (hT : 0 ≤ T)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolField a hT (f - f') =
      maximalRegularitySolField a hT f -
        maximalRegularitySolField a hT f' := by
  exact map_sub (maximalRegularitySolFieldCLM a hT) f f'

def maximalRegularityDuhamelSolField (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 2)) T :=
  maximalRegularityHomogeneousSolField a T u₀ +
    maximalRegularitySolField a hT.le f

def maximalRegularityDuhamelSolFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 1)) T :=
  maximalRegularityHomogeneousSolFieldHa1 a T u₀ +
    maximalRegularitySolFieldHa1 a hT f

def maximalRegularityDuhamelMap (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    MaximalRegularitySolutionSpace (g := g) a T :=
  maximalRegularityHomogeneous a T u₀ + maximalRegularityOp a hT f

@[simp] theorem maximalRegularityDuhamelMap_init (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    (maximalRegularityDuhamelMap a hT u₀ f).initial =
      dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀ := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.initial_add,
    maximalRegularityHomogeneous_init]
  change dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀ + 0 = _
  rw [add_zero]

theorem maximalRegularityDuhamelMap_trace0 (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityDuhamelMap a hT u₀ f) =
      dirichletHsInclusion (show a ≤ a + 1 by linarith) u₀ := by
  rw [TimeSobolev.timeH1.trace0_apply]
  exact maximalRegularityDuhamelMap_init hT u₀ f

@[simp] theorem maximalRegularityDuhamelMap_deriv (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    (maximalRegularityDuhamelMap a hT u₀ f).deriv =
      maximalRegularityHomogeneousDerivField a T u₀ +
        maximalRegularityDerivField a hT.le f := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.deriv_add]
  rfl

theorem maximalRegularityDuhamelMap_timeDeriv_eq (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityDuhamelMap a hT u₀ f) =
      timeDirichletHsLaplacian g a
          (maximalRegularityDuhamelSolField a hT u₀ f) + f := by
  rw [TimeSobolev.timeH1.timeDeriv_apply,
    maximalRegularityDuhamelMap_deriv]
  rw [maximalRegularityHomogeneousDerivField_eq_laplacian hT.le u₀]
  have hsolve := maximalRegularityOp_solves (a := a) hT f
  rw [maximalRegularityOp_timeDeriv (a := a) hT f] at hsolve
  rw [hsolve, maximalRegularityDuhamelSolField, map_add]
  abel

theorem maximalRegularityDuhamelMap_norm_sub_le_self (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDuhamelMap a hT u₀ f -
        maximalRegularityDuhamelMap a hT u₀ f'‖ ≤
      ‖f - f'‖ := by
  rw [maximalRegularityDuhamelMap, maximalRegularityDuhamelMap, add_sub_add_left_eq_sub,
    ← maximalRegularityOp_sub hT f f']
  exact maximalRegularityOp_norm_le_self hT _

theorem maximalRegularityDuhamelMap_norm_sub_le (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDuhamelMap a hT u₀ f -
        maximalRegularityDuhamelMap a hT u₀ f'‖ ≤
      2 * ‖f - f'‖ := by
  exact (maximalRegularityDuhamelMap_norm_sub_le_self hT u₀ f f').trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem maximalRegularityDuhamelMap_lipschitzWith_one (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1)) :
    LipschitzWith 1 (fun f : timeL2 (DirichletHs g a) T =>
      maximalRegularityDuhamelMap a hT u₀ f) := by
  refine LipschitzWith.of_dist_le_mul fun f f' => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact maximalRegularityDuhamelMap_norm_sub_le_self hT u₀ f f'

theorem maximalRegularityDuhamelMap_lipschitzWith (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1)) :
    LipschitzWith 2 (fun f : timeL2 (DirichletHs g a) T =>
      maximalRegularityDuhamelMap a hT u₀ f) := by
  exact (maximalRegularityDuhamelMap_lipschitzWith_one hT u₀).weaken (by norm_num)

theorem maximalRegularityDuhamelSolField_sub (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularityDuhamelSolField a hT u₀ f -
        maximalRegularityDuhamelSolField a hT u₀ f' =
      maximalRegularitySolField a hT.le (f - f') := by
  rw [maximalRegularitySolField_sub hT.le f f']
  rw [maximalRegularityDuhamelSolField,
    maximalRegularityDuhamelSolField]
  abel

theorem maximalRegularityDuhamelSolField_norm_sub_le (hT : 0 < T)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDuhamelSolField a hT u₀ f -
        maximalRegularityDuhamelSolField a hT u₀ f'‖ ≤
      (1 + T) * ‖f - f'‖ := by
  rw [maximalRegularityDuhamelSolField_sub hT u₀ f f']
  exact maximalRegularityOp_norm_Ha2_le (a := a) hT (f - f')

theorem maximalRegularityDuhamelSolFieldHa1_sub
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularityDuhamelSolFieldHa1 a hT u₀ f -
        maximalRegularityDuhamelSolFieldHa1 a hT u₀ f' =
      maximalRegularitySolFieldHa1 a hT (f - f') := by
  rw [maximalRegularitySolFieldHa1_sub hT hT1 f f']
  rw [maximalRegularityDuhamelSolFieldHa1,
    maximalRegularityDuhamelSolFieldHa1]
  abel

theorem maximalRegularityDuhamelSolFieldHa1_norm_sub_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u₀ : DirichletHs g (a + 1))
    (f f' : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDuhamelSolFieldHa1 a hT u₀ f -
        maximalRegularityDuhamelSolFieldHa1 a hT u₀ f'‖ ≤
      2 * Real.sqrt T * ‖f - f'‖ := by
  rw [maximalRegularityDuhamelSolFieldHa1_sub hT hT1 u₀ f f']
  exact maximalRegularitySolFieldHa1_norm_le hT hT1 (f - f')

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
