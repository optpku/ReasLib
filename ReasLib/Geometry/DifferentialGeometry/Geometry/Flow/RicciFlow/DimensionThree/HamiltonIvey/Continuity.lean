/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.OperatorContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Transport
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.FiberRegion

/-! # Uniform bounds and distance to the Hamilton–Ivey region in the moving frame -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
theorem exists_pulledRm_norm_bound
    {T : ℝ} (hT : 0 < T) [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      tensor04FiberNorm (S.base.metric 0) x (uhlenbeckPulledRm04At S basisAt iota t x) ≤ R := by
  let f (q : ℝ × M) := tensor04FiberNorm (S.base.metric q.1) q.2 (S.base.rm04 q.1 q.2)
  have hc : ContinuousOn f (Icc 0 T ×ˢ univ) := tensor04FiberNorm_rm04_continuousOn hT S hS hdim
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).bddAbove_image hc
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro t ht x
  have hle : f (t, x) ≤ R := hR (mem_image_of_mem f ⟨ht, trivial⟩)
  have heq : tensor04FiberNorm (S.base.metric 0) x (uhlenbeckPulledRm04At S basisAt iota t x) =
      f (t, x) := by
    unfold f tensor04FiberNorm tensor0SFiberNorm normSq0S
    apply congrArg Real.sqrt
    exact fiberInner_compUhlenbeck_isometry (s := 4) hT S basisAt iota hiota0 hgram horth0 ht x
      (S.base.rm04 t x) (S.base.rm04 t x)
  exact heq.le.trans (hle.trans (le_max_left _ _))

omit [SigmaCompactSpace M] in
theorem continuousOn_infDist_uhlenbeckPulledRm04At_fiberHamiltonIveyRegion
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    {K : ℝ} (hK : 0 < K) :
    ContinuousOn (fun q : ℝ × M =>
      letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) q.2) :=
        (tensor0SMetricData (I := I) (S.base.metric 0) q.2 4).toCore
      letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) q.2) :=
        @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) q.2)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0)
            q.2 4).toCore
      letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) q.2) :=
        @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) q.2)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0)
            q.2 4).toCore.toCore
      Metric.infDist (uhlenbeckPulledRm04At S basisAt iota q.1 q.2)
        (fiberHamiltonIveyRegion basisAt K q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
  refine continuousOn_of_curvatureOperatorMatrixAt hT S hS hdim
    (fun t A => 2 * Metric.infDist (Matrix.frobeniusEuclidean A)
      (hamiltonIveyConvexMatrixRegionEuclidean K t)) ?_ ?_
  · let e := Matrix.frobeniusEuclidean (m := Fin 3) (n := Fin 3)
    have hcont : Continuous (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ => (p.1, e p.2)) :=
      continuous_fst.prodMk (e.continuous.comp continuous_snd)
    have hmap : MapsTo (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ => (p.1, e p.2))
        (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ hp => ⟨hp.1, trivial⟩
    have hc := (continuousOn_infDist_hamiltonIveyRegion (T := T) hK).comp' hcont.continuousOn hmap
    exact (continuousOn_const (c := (2 : ℝ))).mul hc
  intro t ht x b hb
  have hdist := infDist_fiberHamiltonIveyRegion_eq_two_mul_matrixInfDist_of_orthonormal
    (S.base.metric 0) x basisAt (horth0 x) hK ht.1 _
    (uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule S basisAt iota t x)
  have hframe := curvatureOperatorMatrixAt_pulledTensor_eq_original_moving
    hT S basisAt iota hiota0 hgram ht x
  let moving := uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hm := uhlenbeckMovingBasis_orthonormalBasisAt hT S basisAt iota hiota0 hgram x (horth0 x) ht
  have hchange := curvatureOperatorMatrixEuclidean_infDist_eq_of_orthonormal_bases
    (S.base.metric t) x moving b hm hb (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)
    (K := K) (τ := t)
  exact hdist.trans (congrArg (fun r : ℝ => 2 * r)
    ((congrArg (fun A => Metric.infDist (Matrix.frobeniusEuclidean A)
      (hamiltonIveyConvexMatrixRegionEuclidean K t)) hframe).trans hchange))

end DifferentialGeometry.PDE.RicciFlow
