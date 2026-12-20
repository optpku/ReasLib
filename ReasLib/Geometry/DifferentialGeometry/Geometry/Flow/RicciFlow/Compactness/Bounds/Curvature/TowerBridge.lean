/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvCovDeriv_eq_iterCov (g : SmoothRiemannianMetric I M) (m : ℕ) :
    curvCovDeriv (I := I) (M := M) g m =
      Tensor0SField.domDomCongr ∞ (finCongr (Nat.add_comm 4 m))
        (iterCov (I := I) g 4 (metricRm04 (I := I) g) m) := by
  refine eq_iterCov_of_covStep (I := I) g (metricRm04 (I := I) g)
    (curvCovDeriv (I := I) (M := M) g) ?_ ?_ m
  · refine DFunLike.ext _ _ (fun x => ?_)
    exact ContinuousMultilinearMap.ext fun v => rfl
  · intro n
    rw [curvCovDeriv_succ, curvStep_eq_covStep]
    refine DFunLike.ext _ _ (fun x => ?_)
    exact ContinuousMultilinearMap.ext fun v => rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvCovDeriv_normSq_eq
    (g : SmoothRiemannianMetric I M) (m : Nat) (x : M) :
    normSq0S (I := I) g x (m + 4) (curvCovDeriv (I := I) (M := M) g m x) =
      normSq0S (I := I) g x (4 + m)
        ((iterCov (I := I) g 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04
            (I := I) (M := M) g) m) x) := by
  rw [curvCovDeriv_eq_iterCov, Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvNormSq_eq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : Nat) (t : Real) (x : M) :
    curvDerivNormSq (I := I) (M := M) k (S.base.metric t) x =
      nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  classical
  unfold curvDerivNormSq nablaKRm04NormSqIntrinsic
  rw [curvCovDeriv_normSq_eq (I := I) (M := M) (S.base.metric t) k x]
  exact congrArg
    (fun A => normSq0S (I := I) (S.base.metric t) x (4 + k) (A x))
    (nablaKRm_eq_iterCov (I := I) S t k).symm

end CheegerGromovCompactness
end DifferentialGeometry
