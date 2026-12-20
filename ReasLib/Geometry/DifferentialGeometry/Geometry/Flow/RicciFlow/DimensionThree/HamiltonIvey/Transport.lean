/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Isometry
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.Projection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberInner_compUhlenbeck_isometry
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    {s : ℕ} (X Y : Tensor0SSpace s I x) :
    inner0S (I := I) (S.base.metric 0) x s
        (X.compContinuousLinearMap (fun _ : Fin s => uhlenbeckEndomorphismAt (basisAt x) iota t))
        (Y.compContinuousLinearMap (fun _ : Fin s => uhlenbeckEndomorphismAt (basisAt x) iota t)) =
      inner0S (I := I) (S.base.metric t) x s X Y := by
  classical
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  exact inner0S_compContinuousLinearMap_of_orthonormal (S.base.metric t) (S.base.metric 0)
    moving (basisAt x)
    (uhlenbeckMovingBasis_orthonormalBasisAt hT S basisAt iota hiota0 hgram x (horth0 x) ht)
    (horth0 x) (uhlenbeckEndomorphismAt (basisAt x) iota t)
    (uhlenbeckMovingBasis_apply hT S basisAt iota hiota0 hgram t ht x) X Y

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem uhlenbeckEndomorphism_zero_eq_id
    {x : M}
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0) :
    uhlenbeckEndomorphismAt (basisAt x) iota 0 = (1 : TangentSpace I x →L[ℝ] TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  have hU (a : Fin 3) : uhlenbeckEndomorphismAt (basisAt x) iota 0 (basisAt x a) =
      basisAt x a := by
    rw [uhlenbeckEndomorphism_apply_basis]
    simp [hiota0]
  rw [← (basisAt x).sum_repr v, map_sum]
  simp [hU]

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
theorem uhlenbeckPulledRm04At_zero_eq_rm04
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (x : M) :
    uhlenbeckPulledRm04At S basisAt iota 0 x = S.base.rm04 0 x := by
  apply ContinuousMultilinearMap.ext
  intro m
  change (S.base.rm04 0 x) (fun i : Fin 4 =>
      uhlenbeckEndomorphismAt (basisAt x) iota 0 (m i)) = (S.base.rm04 0 x) m
  rw [show uhlenbeckEndomorphismAt (basisAt x) iota 0 = (1 : TangentSpace I x →L[ℝ] TangentSpace I x) from
    uhlenbeckEndomorphism_zero_eq_id basisAt iota hiota0]
  simp


end DifferentialGeometry.PDE.RicciFlow

end
