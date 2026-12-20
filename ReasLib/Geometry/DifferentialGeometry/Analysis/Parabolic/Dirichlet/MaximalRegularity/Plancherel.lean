/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.L2Space.Parseval
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.DirichletHs.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs

variable {g : SmoothRiemannianMetric (I_half n) M}

def dirichletHsCoeffL {a : ℝ}
    (i : DirichletLaplacianEigenIndex g) :
    DirichletHs g a →L[ℝ] ℝ :=
  (DirichletHs.coordinates (g := g) (σ := a)).evalCLM
    (DirichletHs.norm_sq_eq_tsum) i

@[simp] lemma dirichletHsCoeffL_apply {a : ℝ}
    (i : DirichletLaplacianEigenIndex g)
    (T : DirichletHs g a) :
    dirichletHsCoeffL i T = T.coeff i := rfl

lemma dirichletHsCoeffL_opNorm_le {a : ℝ}
    (i : DirichletLaplacianEigenIndex g) :
    ‖dirichletHsCoeffL (a := a) i‖ ≤
      (Real.sqrt (dirichletSobolevWeight i a))⁻¹ :=
  (DirichletHs.coordinates (g := g) (σ := a)).norm_evalCLM_le
    (DirichletHs.norm_sq_eq_tsum) i

def timeModeCoeff {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeL2 ℝ T :=
  (dirichletHsCoeffL i).compLpL 2 (timeMeasure T) f

theorem timeModeCoeff_coeFn {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff f i =ᵐ[timeMeasure T]
      fun t => (f t).coeff i := by
  have h := (dirichletHsCoeffL i).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) f
  exact h.trans
    (Eventually.of_forall fun t => dirichletHsCoeffL_apply i (f t))

theorem timeModeCoeff_add {a : ℝ} {T : ℝ}
    (f₁ f₂ : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff (f₁ + f₂) i =
      timeModeCoeff f₁ i +
        timeModeCoeff f₂ i := by
  unfold timeModeCoeff
  rw [map_add]

theorem timeModeCoeff_smul {a : ℝ} {T : ℝ} (c : ℝ)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff (c • f) i =
      c • timeModeCoeff f i := by
  unfold timeModeCoeff
  rw [map_smul]

theorem norm_timeModeCoeff_le {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖timeModeCoeff f i‖ ≤
      (Real.sqrt (dirichletSobolevWeight i a))⁻¹ * ‖f‖ := by
  refine le_trans
    (((dirichletHsCoeffL i).compLpL 2
      (timeMeasure T)).le_opNorm f) ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  exact le_trans
    (ContinuousLinearMap.norm_compLpL_le
      (dirichletHsCoeffL i))
    (dirichletHsCoeffL_opNorm_le i)

theorem integrable_timeModeCoeff_sq {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    Integrable (fun t => (timeModeCoeff f i t) ^ 2)
      (timeMeasure T) :=
  (Lp.memLp (timeModeCoeff f i)).integrable_sq

theorem norm_timeModeCoeff_sq_eq_integral {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖timeModeCoeff f i‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T,
        (timeModeCoeff f i t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral (timeModeCoeff f i)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, sq_abs]

theorem integrable_weight_mul_coeff_sq {a : ℝ} {T : ℝ}
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    Integrable (fun t => dirichletSobolevWeight i a *
      ((f t).coeff i) ^ 2) (timeMeasure T) := by
  refine ((integrable_timeModeCoeff_sq f i).const_mul
    (dirichletSobolevWeight i a)).congr ?_
  filter_upwards [timeModeCoeff_coeFn f i] with t ht
  rw [ht]

section PlancherelFubini

variable {a : ℝ} {T : ℝ}
  (f : timeL2 (DirichletHs g a) T)

theorem hasSum_weight_mul_norm_timeModeCoeff_sq :
    HasSum (fun i => dirichletSobolevWeight i a *
      ‖timeModeCoeff f i‖ ^ 2) (‖f‖ ^ 2) := by
  exact Lp.hasSum_weighted_sq_of_coeff f (timeModeCoeff f)
    (fun i => dirichletSobolevWeight_nonneg i a) DirichletHs.coeff
    ((DirichletHs.coordinates (g := g) (σ := a)).hasSum_sq
      (DirichletHs.norm_sq_eq_tsum)) (timeModeCoeff_coeFn f)

theorem summable_weight_mul_norm_timeModeCoeff_sq :
    Summable (fun i => dirichletSobolevWeight i a *
      ‖timeModeCoeff f i‖ ^ 2) := by
  exact (hasSum_weight_mul_norm_timeModeCoeff_sq (f := f)).summable

theorem norm_sq_eq_tsum_timeModeCoeff :
    ‖f‖ ^ 2 =
      ∑' i, dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2 := by
  exact (hasSum_weight_mul_norm_timeModeCoeff_sq (f := f)).tsum_eq.symm

end PlancherelFubini

theorem norm_sq_le_of_weighted_perMode_le {a b : ℝ} {T : ℝ} {C : ℝ}
    (gT : timeL2 (DirichletHs g b) T)
    (fT : timeL2 (DirichletHs g a) T)
    (hbound : ∀ i : DirichletLaplacianEigenIndex g,
      dirichletSobolevWeight i b *
          ‖timeModeCoeff gT i‖ ^ 2 ≤
        C ^ 2 * (dirichletSobolevWeight i a *
          ‖timeModeCoeff fT i‖ ^ 2)) :
    ‖gT‖ ^ 2 ≤ C ^ 2 * ‖fT‖ ^ 2 := by
  exact hasSum_le hbound
    (hasSum_weight_mul_norm_timeModeCoeff_sq (f := gT))
    ((hasSum_weight_mul_norm_timeModeCoeff_sq (f := fT)).mul_left (C ^ 2))

theorem norm_le_of_weighted_perMode_le {a b : ℝ} {T : ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (gT : timeL2 (DirichletHs g b) T)
    (fT : timeL2 (DirichletHs g a) T)
    (hbound : ∀ i : DirichletLaplacianEigenIndex g,
      dirichletSobolevWeight i b *
          ‖timeModeCoeff gT i‖ ^ 2 ≤
        C ^ 2 * (dirichletSobolevWeight i a *
          ‖timeModeCoeff fT i‖ ^ 2)) :
    ‖gT‖ ≤ C * ‖fT‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  exact norm_sq_le_of_weighted_perMode_le gT fT hbound

theorem timeModeCoeff_injective {b : ℝ} {T : ℝ}
    {f₁ f₂ : timeL2 (DirichletHs g b) T}
    (h : ∀ i, timeModeCoeff f₁ i =
      timeModeCoeff f₂ i) :
    f₁ = f₂ := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sq_eq_tsum_timeModeCoeff (f := f₁ - f₂)]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  intro i
  have he : timeModeCoeff (f₁ - f₂) i = 0 :=
    (map_sub ((dirichletHsCoeffL i).compLpL 2 (timeMeasure T)) f₁ f₂).trans
      (sub_eq_zero.mpr (h i))
  simp [he]

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
