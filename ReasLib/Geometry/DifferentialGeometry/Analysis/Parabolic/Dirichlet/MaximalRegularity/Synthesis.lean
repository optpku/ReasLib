/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.L2Space.Orthogonal
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.Plancherel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.DirichletHs.FiniteSupport

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
open scoped Classical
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

private theorem norm_dirichletHsBasisVec {σ : ℝ}
    (i : DirichletLaplacianEigenIndex g) :
    ‖DirichletHs.basisVec g σ i‖ =
      Real.sqrt (dirichletSobolevWeight i σ) := by
  exact (DirichletHs.coordinates (g := g) (σ := σ)).norm_single
    (DirichletHs.norm_sq_eq_tsum) i (DirichletHs.basisVec_coeff g σ i)

variable {σ : ℝ} {T : ℝ}

private theorem inner_dirichletHsBasisVec_eq_zero
    {i j : DirichletLaplacianEigenIndex g}
    (hij : i ≠ j) :
    (inner ℝ (DirichletHs.basisVec g σ i)
      (DirichletHs.basisVec g σ j) : ℝ) = 0 := by
  classical
  rw [(DirichletHs.coordinates (g := g) (σ := σ)).inner_single_left
    (DirichletHs.norm_sq_eq_tsum) i (DirichletHs.basisVec_coeff g σ i)]
  change _ * (DirichletHs.basisVec g σ j).coeff i = 0
  rw [DirichletHs.basisVec_coeff g σ j i, ite_eq_right hij, mul_zero]

private theorem summable_singleModeTimeL2
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T)
    (hsum : Summable (fun i => dirichletSobolevWeight i σ * ‖gFam i‖ ^ 2)) :
    Summable (fun i => Lp.smulConst (DirichletHs.basisVec g σ i) (gFam i)) := by
  apply (Lp.summable_smulConst_iff (x := DirichletHs.basisVec g σ)
    (fun _ _ hij => inner_dirichletHsBasisVec_eq_zero hij) gFam).mpr
  refine hsum.congr fun i => ?_
  rw [norm_dirichletHsBasisVec, Real.sq_sqrt (dirichletSobolevWeight_nonneg i σ)]

def timeL2OfModes
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T) :
    timeL2 (DirichletHs g σ) T :=
  ∑' i, Lp.smulConst (DirichletHs.basisVec g σ i) (gFam i)

theorem timeL2OfModes_timeModeCoeff
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T)
    (hsum : Summable (fun i => dirichletSobolevWeight i σ *
      ‖gFam i‖ ^ 2))
    (j : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (timeL2OfModes (σ := σ) gFam) j =
      gFam j := by
  exact Lp.compLpL_tsum_smulConst (x := DirichletHs.basisVec g σ)
    (u := gFam) (summable_singleModeTimeL2 gFam hsum)
    (dirichletHsCoeffL j) j (fun i => DirichletHs.basisVec_coeff g σ i j)

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
