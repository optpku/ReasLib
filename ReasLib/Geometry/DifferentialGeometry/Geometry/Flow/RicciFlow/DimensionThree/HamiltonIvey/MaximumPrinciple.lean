/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Convex.Bundle
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.RegionTransfer
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.TensorInnerLaplacian
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.CurvatureEvolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.FixedFrameEvolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.TensorExtension
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
import ReasLib.Geometry.DifferentialGeometry.Topology.FiberBundle.Separation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set Filter
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

private noncomputable def regionSource
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (p ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * inner ℝ
    (hamiltonIveyMatrixReactionEuclidean (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) p)))
    (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν))

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSource_le_regionSupportDeriv_of_tangent
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (x : M)
    {p ν : Tensor04At (I := I) (M := M) x}
    (hp : p ∈ fiberHamiltonIveyRegion basisAt K t x)
    (hν : ν ∈ fiberHamiltonIveyNormalDirections (I := I) g basisAt x)
    (htangent : fiberHamiltonIveySupport (I := I) g basisAt K t x ν = inner0S (I := I) g x 4 ν p) :
    regionSource (I := I) g basisAt x p ν ≤
      fiberHamiltonIveySupportDeriv (I := I) g basisAt K t x ν := by
  rcases hp with ⟨hpalg, hpmat⟩
  let w : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν)
  let A : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hpalg⟩)
  have hA : A ∈ hamiltonIveyConvexMatrixRegionEuclidean K t := by
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    simpa [A, LinearIsometryEquiv.symm_apply_apply] using hpmat
  have hv : w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K t) :=
    (mem_finiteSupportDirections_hamiltonIvey_region_iff hK ht w).mpr hν
  have htouching : hamiltonIveyConvexMatrixRegionSupportEuclidean K t w = inner ℝ w A := by
    rw [inner0S_symm (I := I) (s := 4) g x ν p,
      inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix g x (basisAt x) (horth0 x) hpalg ν] at htangent
    exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) htangent
  unfold regionSource fiberHamiltonIveySupportDeriv
  rw [fiberHamiltonIveyProjectedMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hpalg]
  exact mul_le_mul_of_nonneg_left
    (hamiltonIveyConvexMatrixRegionSupportEuclidean_reaction_le_deriv hK ht w hv A hA htouching)
    (by norm_num)

section PulledScalarization

private noncomputable def regionSupportVector
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (ν : Tensor04At (I := I) (M := M) x) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν)

private noncomputable def pulledRmComp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) : FourComp M (Fin 3) :=
  fun t x a b c d => tensor04StandardAt (uhlenbeckPulledRm04At S basisAt iota t x)
    (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)

private noncomputable def uhlenbeckPullbackTensorAt
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (A : Tensor04At (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x :=
  A.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem pulledMatrix_eq_curvatureOperatorMatrixAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x =
      Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩) := by
  have hmain := uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
    (I := I) (M := M) (x := x) (basis := basisAt x)
    (A := ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩)
    (pulledRm := pulledRmComp S basisAt iota) (t := t)
    (by intro a b c d; rfl)
  rw [← hmain]
  unfold Matrix.frobeniusEuclidean uhlenbeckCurvatureOperatorMatrixAsMatrix
    uhlenbeckCurvatureOperatorMatrix pulledRmComp
  rfl

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem pulledScalarization_eq
    (g : SmoothRiemannianMetric I M)
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (uhlenbeckPulledRm04At S basisAt iota t x) ν =
      4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x)
        (regionSupportVector g basisAt x ν) := by
  have hmain := inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix (I := I) g x (basisAt x) horth hAlg ν
  rw [← pulledMatrix_eq_curvatureOperatorMatrixAt (I := I) (M := M) S basisAt iota t x hAlg] at hmain
  rw [real_inner_comm] at hmain
  simpa [regionSupportVector] using hmain

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem regionSource_at_pulled_eq
    (g : SmoothRiemannianMetric I M)
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    regionSource g basisAt x (uhlenbeckPulledRm04At S basisAt iota t x) ν =
      4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean
        (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x))
        (regionSupportVector g basisAt x ν) := by
  have hreg : fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) (uhlenbeckPulledRm04At S basisAt iota t x) =
      curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩ :=
    fiberHamiltonIveyProjectedMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hAlg
  unfold regionSource
  rw [hreg]
  rw [← pulledMatrix_eq_curvatureOperatorMatrixAt (I := I) (M := M) S basisAt iota t x hAlg]
  simp [regionSupportVector]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupportVector_norm_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (ν : Tensor04At (I := I) (M := M) x) :
    ‖regionSupportVector g basisAt x ν‖ ≤ tensor04FiberNorm (I := I) g x ν / 2 := by
  let pν : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := algebraicCurvatureTensorProjection (I := I) g x ν
  have hmain := inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix (I := I) g x (basisAt x) horth pν.2
    (pν : Tensor04At (I := I) (M := M) x)
  have hid : algebraicCurvatureTensorProjection (I := I) g x (pν : Tensor04At (I := I) (M := M) x) = pν :=
    algebraicCurvatureTensorProjection_coe (I := I) g x pν
  have hreg : Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) (pν : Tensor04At (I := I) (M := M) x)) =
      Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) pν) := by
    unfold fiberHamiltonIveyProjectedMatrix
    rw [hid]
  have hw : Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) pν) =
      regionSupportVector g basisAt x ν := by
    unfold regionSupportVector
    rw [fiberHamiltonIveyProjectedMatrix]
  have h4 : inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) =
      4 * ‖regionSupportVector g basisAt x ν‖ ^ 2 := by
    have hA : Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) (pν : Tensor04At (I := I) (M := M) x)) =
        regionSupportVector g basisAt x ν := hreg.trans hw
    rw [hA, hw] at hmain
    simpa [norm_sq_eq_re_inner] using hmain
  have hsqrt : ‖regionSupportVector g basisAt x ν‖ =
      Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := by
    have hnn : 0 ≤ inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) :=
      MetricFiberData.inner_nonneg (tensor0SMetricData (I := I) g x 4) (pν : Tensor04At (I := I) (M := M) x)
    have hsq : ‖regionSupportVector g basisAt x ν‖ ^ 2 =
        inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) / 4 := by
      linarith [h4]
    have hsqrt' : Real.sqrt (‖regionSupportVector g basisAt x ν‖ ^ 2) = ‖regionSupportVector g basisAt x ν‖ :=
      Real.sqrt_sq (norm_nonneg (regionSupportVector g basisAt x ν))
    calc
      ‖regionSupportVector g basisAt x ν‖ = Real.sqrt (‖regionSupportVector g basisAt x ν‖ ^ 2) := hsqrt'.symm
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) / 4) := by rw [hsq]
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / Real.sqrt 4 := by
            rw [Real.sqrt_div hnn (4 : ℝ)]
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := by norm_num
  calc
    ‖regionSupportVector g basisAt x ν‖
        = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := hsqrt
    _ ≤ tensor04FiberNorm (I := I) g x ν / 2 := by
      have hle : tensor04FiberNorm (I := I) g x (pν : Tensor04At (I := I) (M := M) x) ≤
          tensor04FiberNorm (I := I) g x ν := algebraicCurvatureTensorProjection_norm_le (I := I) g x ν
      have hle' : Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) ≤
          tensor04FiberNorm (I := I) g x ν := by
        unfold tensor04FiberNorm at hle ⊢
        exact hle
      exact div_le_div_of_nonneg_right hle' (by norm_num)

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupportVector_sub
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (ν₁ ν₂ : Tensor04At (I := I) (M := M) x) :
    regionSupportVector g basisAt x (ν₁ - ν₂) =
      regionSupportVector g basisAt x ν₁ - regionSupportVector g basisAt x ν₂ := by
  unfold regionSupportVector fiberHamiltonIveyProjectedMatrix
  have hsub' : algebraicCurvatureTensorProjection (I := I) g x (ν₁ - ν₂) =
      algebraicCurvatureTensorProjection (I := I) g x ν₁ - algebraicCurvatureTensorProjection (I := I) g x ν₂ :=
    (algebraicCurvatureTensorProjection (I := I) g x).map_sub ν₁ ν₂
  rw [hsub']
  ext ij
  simp only [Matrix.frobeniusEuclidean_apply, curvatureOperatorMatrixAt]
  exact Tensor0SSpace.sub_apply 4 x (algebraicCurvatureTensorProjection (I := I) g x ν₁ : Tensor04At (I := I) (M := M) x)
    (algebraicCurvatureTensorProjection (I := I) g x ν₂ : Tensor04At (I := I) (M := M) x)
    (vec4 (basisAt x (bivectorIndex3 ij.1).1) (basisAt x (bivectorIndex3 ij.1).2)
      (basisAt x (bivectorIndex3 ij.2).2) (basisAt x (bivectorIndex3 ij.2).1))

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSource_lipschitzOn_closedBall_uniform
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    (R : ℝ) :
    ∃ L : NNReal, ∀ x : M, ∀ ν : Tensor04At (I := I) (M := M) x,
      letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
        (tensor0SMetricData (I := I) g x 4).toCore
      letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
      letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
      LipschitzOnWith (L * ‖ν‖₊)
        (fun p : Tensor04At (I := I) (M := M) x => regionSource g basisAt x p ν)
        (Metric.closedBall 0 (2 * R)) := by
  classical
  rcases hamiltonIveyMatrixReactionEuclidean_lipschitzOn_closedBall R with ⟨Lst, hLst⟩
  refine ⟨Lst, ?_⟩
  intro x ν
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  have hnorm_eq : ∀ A : Tensor04At (I := I) (M := M) x,
      tensor04FiberNorm (I := I) g x A = ‖A‖ := tensor0SFiberNorm_eq_norm (I := I) g x
  have hw : ∀ A : Tensor04At (I := I) (M := M) x,
      ‖regionSupportVector g basisAt x A‖ ≤ ‖A‖ / 2 := by
    intro A
    have h := regionSupportVector_norm_le (I := I) g x basisAt (horth x) A
    rwa [hnorm_eq A] at h
  have hAball : ∀ A : Tensor04At (I := I) (M := M) x,
      A ∈ Metric.closedBall 0 (2 * R) →
        regionSupportVector g basisAt x A ∈ Metric.closedBall 0 R := by
    intro A hA
    have hA' : ‖A‖ ≤ 2 * R := by
      simpa [dist_eq_norm, sub_zero] using (Metric.mem_closedBall.mp hA)
    have hle := hw A
    rw [Metric.mem_closedBall]
    rw [dist_eq_norm, sub_zero]
    nlinarith
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro p hp q hq
  rw [dist_eq_norm, dist_eq_norm]
  let Ap : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x p
  let Aq : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x q
  let wν : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x ν
  have hsrc : regionSource g basisAt x p ν - regionSource g basisAt x q ν =
      4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
        hamiltonIveyMatrixReactionEuclidean Aq) wν := by
    dsimp [Ap, Aq, wν]
    unfold regionSource
    simp only [regionSupportVector]
    rw [← mul_sub]
    congr 1
    rw [← inner_sub_left]
  have h1 : |inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
      hamiltonIveyMatrixReactionEuclidean Aq) wν| ≤
      ‖hamiltonIveyMatrixReactionEuclidean Ap - hamiltonIveyMatrixReactionEuclidean Aq‖ * ‖wν‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (hamiltonIveyMatrixReactionEuclidean Ap -
      hamiltonIveyMatrixReactionEuclidean Aq) wν
    simpa [Real.norm_eq_abs] using h
  have h2 : ‖hamiltonIveyMatrixReactionEuclidean Ap - hamiltonIveyMatrixReactionEuclidean Aq‖ ≤
      (Lst : ℝ) * ‖Ap - Aq‖ := by
    have hLip := hLst.dist_le_mul Ap (hAball p hp) Aq (hAball q hq)
    simpa [dist_eq_norm, Ap, Aq] using hLip
  have h3 : ‖wν‖ ≤ ‖ν‖ / 2 := by
    dsimp [wν]
    exact hw ν
  have h4 : ‖Ap - Aq‖ ≤ ‖p - q‖ / 2 := by
    have hsub : regionSupportVector g basisAt x (p - q) =
        regionSupportVector g basisAt x p - regionSupportVector g basisAt x q :=
      regionSupportVector_sub (I := I) g basisAt x p q
    have h := hw (p - q)
    rwa [hsub] at h
  have habs : |regionSource g basisAt x p ν - regionSource g basisAt x q ν| ≤ (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := by
    rw [hsrc]
    calc
      |4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
          hamiltonIveyMatrixReactionEuclidean Aq) wν|
          = 4 * |inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
              hamiltonIveyMatrixReactionEuclidean Aq) wν| := by
            rw [abs_mul]
            norm_num
      _ ≤ 4 * (‖hamiltonIveyMatrixReactionEuclidean Ap -
          hamiltonIveyMatrixReactionEuclidean Aq‖ * ‖wν‖) := by
            exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * (((Lst : ℝ) * ‖Ap - Aq‖) * (‖ν‖ / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _)
              (mul_nonneg (NNReal.coe_nonneg Lst) (norm_nonneg _))) (by norm_num)
      _ ≤ 4 * (((Lst : ℝ) * (‖p - q‖ / 2)) * (‖ν‖ / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h4 (NNReal.coe_nonneg Lst))
              le_rfl (by positivity) (by positivity)) (by norm_num)
      _ = (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := by ring
  have hcoef : (Lst : ℝ) * ‖ν‖ = ((Lst * ‖ν‖₊ : NNReal) : ℝ) := by
    rw [NNReal.coe_mul]
    simp
  rw [Real.norm_eq_abs]
  calc
    |regionSource g basisAt x p ν - regionSource g basisAt x q ν| ≤ (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := habs
    _ = ((Lst * ‖ν‖₊ : NNReal) : ℝ) * ‖p - q‖ := by rw [hcoef]

end PulledScalarization

section FiberRegionFlatPredicate

private noncomputable def fiberRegionFlat
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (t : ℝ) (x₀ : M) (ν : (x : M) → Tensor04At (I := I) (M := M) x) : Prop :=
  ∃ (η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (nablaη : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (nabla2η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 6)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x₀)),
    OrthonormalBasisAt (I := I) (S.base.metric t) x₀ basis ∧
    (∀ᶠ y in 𝓝 x₀, ν y = uhlenbeckPullbackTensorAt (I := I) basisAt iota t y (η y)) ∧
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
      (S.base.connection t) η nablaη ∧
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
      (S.base.connection t) nablaη nabla2η ∧
    nablaη x₀ = 0 ∧
    metricTrace0S2TensorInBasis (I := I) (basis := basis)
      (identityInvMetric (Idx := Fin 3)) (nabla2η x₀) = 0

end FiberRegionFlatPredicate

section FiberMaximumPrinciple

open DifferentialGeometry.Analysis.Parabolic

variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
variable (iota : MatrixComp M (Fin 3))
variable (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
variable (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)

private noncomputable def intrinsicUhlenbeckIota
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x)) :
    MatrixComp M (Fin 3) :=
  Classical.choose (uhlenbeckIotaOfSolution (I := I) (M := M) hT S
    (solutionInverseMetricComponents (I := I) (M := M) S basisAt)
    (fun x i j => solutionInverseMetricComponents_entry_continuousOn
      (I := I) (M := M) hT S hS basisAt x i j)
    (fun x v w => ricciAt_continuousOn_time (I := I) (M := M) hT S hS x v w)
    (fun a x => basisAt x a)
    (fun a k : Fin 3 => if a = k then 1 else 0))

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem intrinsicUhlenbeckIota_spec :
    (∀ x : M, ∀ a k : Fin 3,
      intrinsicUhlenbeckIota hT S hS basisAt 0 x a k = if a = k then 1 else 0) ∧
    (∀ x : M, ContinuousOn (fun t : ℝ => intrinsicUhlenbeckIota hT S hS basisAt t x)
      (Set.Icc 0 T)) ∧
    FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le)
      (intrinsicUhlenbeckIota hT S hS basisAt)
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (intrinsicUhlenbeckIota hT S hS basisAt) t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (intrinsicUhlenbeckIota hT S hS basisAt) 0 x a b) := by
  classical
  let iota : MatrixComp M (Fin 3) := intrinsicUhlenbeckIota hT S hS basisAt
  have hraw := Classical.choose_spec (uhlenbeckIotaOfSolution (I := I) (M := M) hT S
    (solutionInverseMetricComponents (I := I) (M := M) S basisAt)
    (fun x i j => solutionInverseMetricComponents_entry_continuousOn
      (I := I) (M := M) hT S hS basisAt x i j)
    (fun x v w => ricciAt_continuousOn_time (I := I) (M := M) hT S hS x v w)
    (fun a x => basisAt x a)
    (fun a k : Fin 3 => if a = k then 1 else 0))
  have hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0 := hraw.1
  have hiota_cont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T) := hraw.2.1
  have hiota_deriv : ∀ t : ℝ, t ∈ Set.Ico 0 T → ∀ x : M, ∀ a k : Fin 3,
      HasDerivWithinAt (fun s : ℝ => iota s x a k)
        (∑ l : Fin 3, uhlenbeckRupOfSolution (I := I) S
          (solutionInverseMetricComponents S basisAt) (fun a x => basisAt x a) t x l k *
            iota t x a l)
        (Set.Ici 0) t := hraw.2.2
  have hframeODE : FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) := by
    intro t x a k
    have hderiv := hiota_deriv (t : ℝ) ⟨le_of_lt t.2.1, t.2.2⟩ x a k
    have hnhds : Set.Ici 0 ∈ 𝓝 (t : ℝ) := by
      have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝 (t : ℝ) := Ioi_mem_nhds t.2.1
      exact Filter.mem_of_superset hpos (by intro s hs; exact le_of_lt (show (0 : ℝ) < s from hs))
    exact (hderiv.hasDerivAt hnhds).hasDerivWithinAt
  have hgram' : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b := by
    let gInv : Real → DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3) :=
      solutionInverseMetricComponents (I := I) (M := M) S basisAt
    have hcompat : RicciEndomorphismCompatibleInFrame
        (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (ricciCompInFrame (I := I) S (fun a x => basisAt x a))
        (uhlenbeckRupOfSolution (I := I) S gInv (fun a x => basisAt x a)) := by
      exact ricciOneUpCompatible_of_inverseMetric (I := I) (M := M) S gInv (fun a x => basisAt x a)
        (by intro t x i j; exact solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt t x i j)
        (by intro t x i j; exact solutionInverseMetricComponents_symm (I := I) (M := M) S basisAt t x i j)
    have hmetric : MetricCompRicciFlowInFrameOn (D := RealTimeInterval.closed 0 T hT.le)
        (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (ricciCompInFrame (I := I) S (fun a x => basisAt x a)) := by
      intro τ x i j
      exact metricCompInFrame_hasDerivWithinAt (I := I) S hS (fun a x => basisAt x a) τ x i j
    have hgram_cont : ∀ x : M, ∀ a b : Fin 3,
        ContinuousOn (fun s : ℝ =>
          movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota s x a b)
          (Set.Icc 0 T) := by
      intro x a b
      exact movingFrameGram_continuousOn_of_metricFamily (I := I) (M := M) hT S hS
        iota hiota_cont (fun a x => basisAt x a) a b
    intro t ht x a b
    exact movingFrameGramInFrame_eq_initial_of_ricci_flow
      (D := RealTimeInterval.closed 0 T hT.le) (T := T)
      (metricCompInFrame (I := I) S (fun a x => basisAt x a))
      (ricciCompInFrame (I := I) S (fun a x => basisAt x a))
      iota (uhlenbeckRupOfSolution (I := I) S gInv (fun a x => basisAt x a))
      hmetric hframeODE hcompat (by
        intro s hs
        change s ∈ Set.Ioo 0 T
        exact hs)
      hgram_cont ht x a b
  constructor
  · intro x a k
    simpa [iota] using hiota0 x a k
  · constructor
    · simpa [iota] using hiota_cont
    · constructor
      · simpa [iota] using hframeODE
      · intro t ht x a b
        simpa [iota] using hgram' t ht x a b

private def fiberRegionSet
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K t : ℝ) (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  fiberHamiltonIveyRegion basisAt K (max t 0) x

private def fiberRegionSupport
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K t : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  fiberHamiltonIveySupport (I := I) (S.base.metric 0) basisAt K (max t 0) x ν

private def fiberRegionSource
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (p ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  regionSource (I := I) (S.base.metric 0) basisAt x p ν

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fiberRegionPropagationOn_of_flatSupport
    {T : ℝ} (hT : 0 < T) [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    {K : ℝ} (hK : 0 < K)
    (hinit : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈ fiberHamiltonIveyRegion basisAt K 0 x)
    (hsol : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota))
    (hflat : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T)
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt)
        (fiberRegionSupport hT (I := I) (M := M) S basisAt K)) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberHamiltonIveyRegion basisAt K t x := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun x => inferInstance
  rcases exists_pulledRm_norm_bound (I := I) (M := M) hT S hS hdim basisAt iota hiota0 hgram horth0 with
    ⟨R, _, hbound⟩
  rcases regionSource_lipschitzOn_closedBall_uniform (I := I) (S.base.metric 0) basisAt horth0 R with
    ⟨L, hL⟩
  let hCclosed : ∀ t x, @IsClosed (Tensor04At (I := I) (M := M) x)
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ
        (Tensor04At (I := I) (M := M) x) _ _ _
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fiberRegionSet (I := I) (M := M) basisAt K t x) := by
    intro t x
    exact isClosed_fiberHamiltonIveyRegion (I := I) (S.base.metric 0)
      basisAt (τ := max t 0) hK x
  let hCconvex : ∀ t x, Convex ℝ (fiberRegionSet (I := I) (M := M) basisAt K t x) := by
    intro t x
    exact convex_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hCne : ∀ t x, (fiberRegionSet (I := I) (M := M) basisAt K t x).Nonempty := by
    intro t x
    exact nonempty_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hCzero : ∀ t x, (0 : Tensor04At (I := I) (M := M) x) ∈ fiberRegionSet (I := I) (M := M) basisAt K t x := by
    intro t x
    exact zero_mem_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hsupp : ∀ t x p, p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt x →
          inner ℝ ν p ≤ fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν := by
    intro t x p
    exact fiberHamiltonIveyRegion_mem_iff_forall_support_le (I := I) (S.base.metric 0)
      basisAt x (horth0 x) hK (le_max_right t 0) p
  let hsupport_sup : ∀ t x ν,
      ν ∈ fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt x →
      fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν =
        sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
          q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x ∧ r = inner ℝ q ν} := by
    intro t x ν _
    exact fiberHamiltonIveySupport_eq_sSup (I := I) (S.base.metric 0)
      basisAt x (horth0 x) hK (le_max_right t 0) ν
  let hNnormal : ∀ t x, ∀ p : Tensor04At (I := I) (M := M) x,
      p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x → ∀ ν : Tensor04At (I := I) (M := M) x,
      (∀ q : Tensor04At (I := I) (M := M) x, q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x →
        inner ℝ ν (q - p) ≤ 0) → ν ∈ fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt x := by
    intro t x p _ ν hnormal
    exact fiberHamiltonIveyRegion_normal (I := I) (S.base.metric 0)
      basisAt x (horth0 x) hK (le_max_right t 0) (p := p) hnormal
  let hCdist_cont : ContinuousOn
      (fun q : ℝ × M => Metric.infDist (uhlenbeckPulledRm04At S basisAt iota q.1 q.2)
        (fiberRegionSet (I := I) (M := M) basisAt K q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
    have h := continuousOn_infDist_uhlenbeckPulledRm04At_fiberHamiltonIveyRegion
      (I := I) (M := M) hT S hS hdim basisAt horth0 iota
      hiota0 hgram hK
    refine h.congr ?_
    intro q hq
    exact congrArg (Metric.infDist (uhlenbeckPulledRm04At S basisAt iota q.1 q.2)) (by
      dsimp [fiberRegionSet]
      rw [max_eq_left (show (0 : ℝ) ≤ q.1 from hq.1.1)])
  let hsupport_cont : ∀ ν : (x : M) → Tensor04At (I := I) (M := M) x, ∀ x : M,
      ContinuousOn (fun t : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K t x (ν x))
        (Set.Icc 0 T) := by
    intro ν x
    have h : ContinuousOn (fun t => fiberHamiltonIveySupport (I := I) (S.base.metric 0) basisAt K t x (ν x))
        (Set.Icc 0 T) := fun t ht =>
      (fiberHamiltonIveySupport_hasDerivAt (I := I) (S.base.metric 0)
        basisAt hK ht.1 x (ν x)).continuousAt.continuousWithinAt
    exact h.congr fun t ht => by simp only [fiberRegionSupport, max_eq_left ht.1]
  let hsupport_time : ∀ ν : (x : M) → Tensor04At (I := I) (M := M) x,
      ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M,
      HasDerivAt (fun s : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K s x (ν x))
        (fiberHamiltonIveySupportDeriv (I := I) (S.base.metric 0) basisAt K t x (ν x)) t := by
    intro ν t ht htpos x
    apply (fiberHamiltonIveySupport_hasDerivAt (I := I) (S.base.metric 0)
      basisAt hK ht.1 x (ν x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds htpos] with s hs
    simp only [fiberRegionSupport, max_eq_left (le_of_lt (show 0 < s from hs))]
  let htangent : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : Tensor04At (I := I) (M := M) x,
      p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x →
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt x →
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν = inner ℝ ν p →
        fiberRegionSource hT (I := I) (M := M) S basisAt x p ν ≤
          fiberHamiltonIveySupportDeriv (I := I) (S.base.metric 0) basisAt K t x ν := by
    intro t ht htpos x p hp ν hν htangent
    dsimp [fiberRegionSet] at hp
    dsimp [fiberRegionSupport] at htangent
    rw [max_eq_left ht.1] at hp htangent
    exact regionSource_le_regionSupportDeriv_of_tangent (I := I) (S.base.metric 0) basisAt
      horth0 hK ht.1 x hp hν htangent
  have hres : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberRegionSet (I := I) (M := M) basisAt K t x :=
    bundle_closed_convex_time_dependent_heat_reaction_mem_of_support_tangent
      (V := fun x : M => Tensor04At (I := I) (M := M) x)
      (flowG (I := I) S) hT
      (fiberRegionFlat (I := I) (M := M) S basisAt iota)
      (fun t x => fiberRegionSet (I := I) (M := M) basisAt K t x)
      (fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt)
      (fiberRegionSupport hT (I := I) (M := M) S basisAt K)
      (fiberHamiltonIveySupportDeriv (I := I) (S.base.metric 0) basisAt K)
      hCclosed hCconvex hCne hsupp hsupport_sup hNnormal
      (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
      (uhlenbeckPulledRm04At S basisAt iota)
      hsol R hbound 0 (fun t _ x => by
        rw [Metric.infDist_zero_of_mem (hCzero t x)]) L
      (fun t ht x ν => by simpa [fiberRegionSource] using hL x ν)
      hCdist_cont hflat hsupport_cont hsupport_time htangent (fun x => by simpa [fiberRegionSet] using hinit x)
  intro t ht x
  have hmem := hres t ht x
  have hmax : max t 0 = t := max_eq_left ht.1
  rwa [fiberRegionSet, hmax] at hmem

end FiberMaximumPrinciple

section FiberHeatReactionSolution

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Dim3Reaction

variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] in
private theorem curvatureOperatorMatrixAt_compU_eq_moving
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨(A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
          (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t),
          compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
            (uhlenbeckEndomorphismAt (basisAt x) iota t) A⟩ =
      curvatureOperatorMatrixAt (I := I) x
        (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x) A := by
  classical
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  ext p q
  unfold curvatureOperatorMatrixAt
  rw [tensor04StandardAt_compContinuousLinearMap (A : Tensor04At (I := I) (M := M) x)
    (uhlenbeckEndomorphismAt (basisAt x) iota t)]
  simp [uhlenbeckMovingBasis_apply]

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem tangentSection_cont_constBase_of_fiber_cont
    {x : M} {P : Type*} [TopologicalSpace P] {w : P → TangentSpace I x}
    (hw : Continuous w) :
    Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (w p)) := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hlin : Continuous (fun p : P => e.linearMapAt ℝ x (w p)) := by
    have h1 : e.linearMapAt ℝ x = e.linearEquivAt ℝ x hx := e.linearMapAt_def_of_mem hx
    rw [h1]
    exact (e.linearEquivAt ℝ x hx).toLinearMap.continuous_of_finiteDimensional.comp hw
  have hpair : ContinuousOn (fun p : P => (x, e.linearMapAt ℝ x (w p))) univ := by
    exact ContinuousOn.prodMk continuousOn_const hlin.continuousOn
  have hsec : ContinuousOn (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (e.symm x (e.linearMapAt ℝ x (w p)))) univ := by
    have hc := e.continuousOn_symm.comp hpair (by intro p _; exact ⟨hx, trivial⟩)
    exact hc
  have hcont : Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (e.symm x (e.linearMapAt ℝ x (w p)))) :=
    continuousOn_univ.mp hsec
  refine hcont.congr ?_
  intro p
  congr 1
  rw [e.linearMapAt_apply, ite_eq_left hx]
  rw [e.symm_apply_apply_mk hx (w p)]

end FiberHeatReactionSolution

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Dim3Reaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]
variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
variable (iota : MatrixComp M (Fin 3))
variable (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
variable (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)

section Helpers

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem fiberRegion_roughLapRm04_mem_algebraicCurvatureTensorSubmodule
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (t : ℝ) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) :
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
        (nablaKRm04Field (I := I) S t 2 x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  have hA1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
      (S.base.connection t) (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) := by
    simpa [nablaKRm04Field_zero] using (nablaKRm04Field_realizes (I := I) S t 0)
  have hA2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
      (S.base.connection t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2) := by
    simpa using (nablaKRm04Field_realizes (I := I) S t 1)
  exact hA1.metricTrace_mem_algebraicCurvatureTensorSubmodule hA2
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t)) basis _

omit [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem fiberRegion_roughLapRm04_component_eq
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {t : ℝ} (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (hOrth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis)
    (a b c d : Fin 3) :
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
        (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)) =
      tensor04StandardAt (I := I) (M := M)
        (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
          (nablaKRm04Field (I := I) S t 2 x))
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis
      (identityInvMetric (Idx := Fin 3)) := by
    exact Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
      (S.base.metric t) basis (by
        intro i j
        simpa [delta3] using hOrth i j)
  rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) (S.base.metric t) basis
    (identityInvMetric (Idx := Fin 3)) hinv (nablaKRm04Field (I := I) S t 2 x)
    (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))]
  rw [← metricTrace0S2TensorInBasis_apply]
  rfl

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pulledRmComp_pullback
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) :
    UhlenbeckPullbackFourComponents iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (pulledRmComp S basisAt iota) := by
  intro t x a b c d
  change tensor04StandardAt (I := I) (M := M) (uhlenbeckPulledRm04At S basisAt iota t x)
      (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
    uhlenbeckPullbackRmInFrame iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) t x a b c d
  convert uhlenbeckPulledRm04At_apply_basis
    (I := I) (M := M) S basisAt iota t x a b c d using 1 ; rfl

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma fiberRegion_pulledComponent_continuousOn_time
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiotaCont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T))
    (x : M) (a b c d : Fin 3) :
    ContinuousOn (fun s : ℝ => tensor04StandardAt (I := I) (M := M)
        (uhlenbeckPulledRm04At S basisAt iota s x)
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
      (Set.Icc 0 T) := by
  classical
  have hiota_comp : ∀ a k : Fin 3, ContinuousOn (fun s : ℝ => iota s x a k) (Set.Icc 0 T) := by
    intro a k
    have h1 : ContinuousOn (fun s : ℝ => iota s x a) (Set.Icc 0 T) := (continuousOn_pi.mp (hiotaCont x)) a
    exact (continuousOn_pi.mp h1) k
  have hrm04_comp : ∀ v w y z : TangentSpace I x,
      ContinuousOn (fun s : ℝ => tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x) v w y z)
        (Set.Icc 0 T) := by
    intro v w y z
    rw [continuousOn_iff_continuous_domRestrict]
    let P : Set ℝ := Set.Icc 0 T
    have hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 P
        (fun t x => S.base.rm04 t x) := by
      exact tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
        hS.rm04Cont (by intro s hs; exact hs)
    have heval := tensor0SFamilyContinuousOnSet.eval_continuous (I := I) (M := M) (s := 4)
      (K := P) (A := fun t x => S.base.rm04 t x) hA
      (P := {q : ℝ // q ∈ P}) (τ := fun p : {q : ℝ // q ∈ P} => p.1)
      (b := fun p : {q : ℝ // q ∈ P} => x)
      continuous_subtype_val (fun p : {q : ℝ // q ∈ P} => p.2) continuous_const
      (v := fun i : Fin 4 => fun p : {q : ℝ // q ∈ P} =>
        if i = 0 then v else if i = 1 then w else if i = 2 then y else z)
      (by
        intro i
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)
    have hmain : Continuous (fun p : {q : ℝ // q ∈ P} =>
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 p.1 x) v w y z) := by
      refine heval.congr (fun p => ?_)
      rfl
    change Continuous (fun p : {q : ℝ // q ∈ Set.Icc 0 T} =>
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 p.1 x) v w y z)
    simpa only [P] using hmain
  have hpoly : ∀ s : ℝ,
      tensor04StandardAt (I := I) (M := M) (uhlenbeckPulledRm04At S basisAt iota s x)
          (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          iota s x a i * iota s x b j * iota s x c k * iota s x d l *
            tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
              (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l) := by
    intro s
    have h := uhlenbeckPulledRm04At_apply_basis (I := I) (M := M) S basisAt iota s x a b c d
    convert h using 1 ; rfl
  rw [continuousOn_congr (fun s hs => hpoly s)]
  refine continuousOn_finsetSum Finset.univ ?_
  intro i _
  refine continuousOn_finsetSum Finset.univ ?_
  intro j _
  refine continuousOn_finsetSum Finset.univ ?_
  intro k _
  refine continuousOn_finsetSum Finset.univ ?_
  intro l _
  have hmul :=
    ((((hiota_comp a i).mul (hiota_comp b j)).mul (hiota_comp c k)).mul (hiota_comp d l)).mul
      (hrm04_comp (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l))
  rw [show (fun s ↦ iota s x a i * iota s x b j * iota s x c k * iota s x d l *
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
        (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l)) =
    (fun s ↦ (((iota s x a i * iota s x b j) * iota s x c k) * iota s x d l) *
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
        (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l)) by rfl]
  exact hmul

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_pulledTensor_scalarization_eq
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (A : Tensor04At (I := I) (M := M) x)
    (hAlg : uhlenbeckPullbackTensorAt basisAt iota t x A ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (uhlenbeckPullbackTensorAt basisAt iota t x A) ν =
      4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix
        (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
          (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
          (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x)
        (regionSupportVector g basisAt x ν) := by
  have hmat : uhlenbeckCurvatureOperatorMatrix
        (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
          (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
          (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x =
      Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPullbackTensorAt basisAt iota t x A, hAlg⟩) := by
    have hmain := uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
      (I := I) (M := M) (x := x) (basis := basisAt x)
      (A := ⟨uhlenbeckPullbackTensorAt basisAt iota t x A, hAlg⟩)
      (pulledRm := fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
        (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
        (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d))
      (t := t)
      (by intro a b c d; rfl)
    rw [← hmain]
    unfold Matrix.frobeniusEuclidean uhlenbeckCurvatureOperatorMatrixAsMatrix uhlenbeckCurvatureOperatorMatrix
    rfl
  have hmain := inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix (I := I) g x (basisAt x) horth hAlg ν
  rw [← hmat] at hmain
  rw [real_inner_comm] at hmain
  simpa [regionSupportVector] using hmain

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_pulledRmComp_eq_rm
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) :
    ∀ a b c d : Fin 3,
      pulledRmComp S basisAt iota t x a b c d =
        rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I)
          (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x i)
          (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x j))) a b c d := by
  intro a b c d
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hmovingOrth : ∀ i j : Fin 3, (S.base.metric t).inner x (moving i) (moving j) = delta3 i j := by
    intro i j
    dsimp [moving]
    exact uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht i j
  calc
    pulledRmComp S basisAt iota t x a b c d
        = tensor04StandardAt (uhlenbeckPulledRm04At S basisAt iota t x)
            (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := rfl
    _ = tensor04StandardAt (S.base.rm04 t x) (moving a) (moving b) (moving c) (moving d) := by
          rw [uhlenbeckPulledRm04At_apply]
          simp [moving, uhlenbeckMovingBasis_apply]
    _ = S.base.rm04 t x (vec4 (I := I) (moving a) (moving b) (moving c) (moving d)) := rfl
    _ = rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))) a b c d := by
          have h := rm04Comp_ortho_eq_rm (I := I) S t (hdim x) moving hmovingOrth (slots4 a b c d)
          have hslots : (fun p : Fin 4 =>
              moving (if p = 0 then a else if p = 1 then b else if p = 2 then c else d)) =
              vec4 (I := I) (moving a) (moving b) (moving c) (moving d) := by
            funext p
            fin_cases p <;> rfl
          rw [← hslots]
          exact h

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_pulledBTensor_eq_bTensorDown
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) (a b c d : Fin 3) :
    uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d =
      bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  let e : Fin 3 → TangentSpace I x := fun a => basisAt x a
  let P : Fin 3 → Fin 3 → ℝ := fun j i => moving.repr (basisAt x i) j
  have hP : ∀ i j : Fin 3, P j i = moving.repr (basisAt x i) j := by
    intro i j
    rfl
  have hmovingOrth : ∀ i j : Fin 3, (S.base.metric t).inner x (moving i) (moving j) = delta3 i j := by
    intro i j
    dsimp [moving]
    exact uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht i j
  have hginv : ∀ i j : Fin 3,
      (∑ k : Fin 3, solutionInverseMetricComponents S basisAt t x i k *
        (S.base.metric t).inner x (basisAt x k) (basisAt x j)) = delta3 i j := by
    intro i j
    have h := solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt t x i j
    simpa [metricCompInFrame, delta3] using h
  have hiotaP : ∀ u v : Fin 3, (∑ i : Fin 3, iota t x u i * P v i) = delta3 u v := by
    intro u v
    calc
      (∑ i : Fin 3, iota t x u i * P v i)
          = moving.repr (∑ i : Fin 3, iota t x u i • basisAt x i) v := by
            rw [map_sum]
            simp [P, smul_eq_mul]
      _ = moving.repr (moving u) v := by
            congr 1
            rw [uhlenbeckMovingBasis_apply, uhlenbeckEndomorphism_apply_basis]
      _ = delta3 u v := by
            rw [moving.repr_self u, Finsupp.single_apply]
            simp [delta3]
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))
  have hBpull : uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d =
      Bt Rf a b c d := by
    let Q := fun i j => iota t x j i
    let A (J : Fin 4 → Fin 3) := Bt Rf (J 0) (J 1) (J 2) (J 3)
    have hinv : (fun u v => ∑ i, P u i * Q i v) =
        (fun u v => if u = v then (1 : ℝ) else 0) := by
      funext u v
      simpa only [Q, delta3, mul_comm, eq_comm] using hiotaP v u
    have hcomp := congrFun (pullbackComponents_comp P Q A) (slots4 a b c d)
    rw [hinv, pullbackComponents_id, pullbackComponents_slots4] at hcomp
    have hframe (i j k l : Fin 3) :
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
          t x i j k l = pullbackComponents P A (slots4 i j k l) := by
      exact uhlenbeckBTensorInFrame_fixedFrame_pullback S t (hdim x)
        (fun a x => basisAt x a) moving P (solutionInverseMetricComponents S basisAt)
        hP hmovingOrth hginv i j k l
    simp_rw [uhlenbeckPullbackRmInFrame, hframe]
    exact hcomp
  calc
    uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d
        = Bt Rf a b c d := hBpull
    _ = bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
          have hrm : ∀ u v w z : Fin 3,
              pulledRmComp S basisAt iota t x u v w z =
                rm Rf u v w z := by
            intro u v w z
            have h := fiberRegion_pulledRmComp_eq_rm (I := I) (M := M) hT S basisAt iota hiota0 hgram
              hdim horth0 ht x u v w z
            simpa [Rf, moving] using h
          unfold Bt bTensorDown
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
          change rm Rf a e b f * rm Rf c e d f =
            pulledRmComp S basisAt iota t x a e b f * pulledRmComp S basisAt iota t x c e d f
          rw [hrm a e b f, hrm c e d f]

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_reaction_eq_reactionState
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) :
    uhlenbeckCurvatureOperatorReaction
        (fun t' x' a b c d => uhlenbeckPullbackRmInFrame iota
          (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
          t' x' a b c d)
        t x =
      hamiltonIveyMatrixReactionEuclidean
        (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x) := by
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))
  have hR : ∀ i j : Fin 3, Rf i j = Rf j i := by
    intro i j
    unfold Rf
    exact ricciAt_symm (I := I) (M := M) S t x (moving i) (moving j)
  have hrm : ∀ a b c d : Fin 3,
      pulledRmComp S basisAt iota t x a b c d = rm Rf a b c d := by
    intro a b c d
    have h := fiberRegion_pulledRmComp_eq_rm (I := I) (M := M) hT S basisAt iota hiota0 hgram
      hdim horth0 ht x a b c d
    simpa [Rf, moving] using h
  have hB : ∀ a b c d : Fin 3,
      uhlenbeckPullbackRmInFrame iota
          (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
          t x a b c d =
        bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
    intro a b c d
    exact fiberRegion_pulledBTensor_eq_bTensorDown (I := I) (M := M) hT S basisAt iota hiota0 hgram
      hdim horth0 ht x a b c d
  exact uhlenbeckReaction_eq_reactionState_at (pulledRm := pulledRmComp S basisAt iota)
    (B := fun t' x' a b c d => uhlenbeckPullbackRmInFrame iota
      (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
      t' x' a b c d)
    t x Rf hR hrm hB

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma fiberRegion_pulledTensor_apply_basis
    {x : M} (Q : Tensor04At (I := I) (M := M) x)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (a b c d : Fin 3) :
    tensor04StandardAt (I := I) (M := M)
        (Q.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
      uhlenbeckPullbackRmInFrame iota
        (fun _s x a b c d => tensor04StandardAt (I := I) (M := M) Q
          (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
        t x a b c d := by
  let P := fun i j => iota t x j i
  let e : Fin 3 → TangentSpace I x := fun i => basisAt x i
  have h := pullbackComponents_apply P e Q (slots4 a b c d)
  have he (i j k l : Fin 3) : e ∘ slots4 i j k l = vec4 (e i) (e j) (e k) (e l) := by
    funext p
    fin_cases p <;> rfl
  have hv : (fun p => ∑ j, P j (slots4 a b c d p) • e j) =
      vec4 (∑ j, P j a • e j) (∑ j, P j b • e j)
        (∑ j, P j c • e j) (∑ j, P j d • e j) := by
    funext p
    fin_cases p <;> rfl
  rw [hv, pullbackComponents_slots4] at h
  simp_rw [he] at h
  rw [tensor04StandardAt_compContinuousLinearMap]
  simp only [uhlenbeckEndomorphism_apply_basis]
  exact h

omit [SigmaCompactSpace M] in
private theorem fiber_region_heat_reaction_on
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hiotaCont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T))
    (hiotaODE : BundleIsomorphismODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a))) :
    (by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota)) := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun x => inferInstance
  classical
  let D : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
  let u : Real → (x : M) → Tensor04At (I := I) (M := M) x := uhlenbeckPulledRm04At S basisAt iota
  let A : Real → M → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun t x => uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x
  let w (x : M) (ν : Tensor04At (I := I) (M := M) x) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    regionSupportVector (I := I) (S.base.metric 0) basisAt x ν
  have hAlg : ∀ (t : ℝ) (x : M), u t x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
    intro t x
    exact uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) S basisAt iota t x
  have hscalar_eq : ∀ (s : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x),
      inner ℝ (u s x) ν = 4 * inner ℝ (A s x) (w x ν) := by
    intro s x ν
    rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x (u s x) ν]
    have hmain := pulledScalarization_eq (I := I) (S.base.metric 0) S basisAt iota s x (horth0 x)
      (hAlg s x) ν
    simpa [A, w, u] using hmain
  let roughLapRm04 : FourComp M (Fin 3) := fun t x a b c d =>
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
      (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
  let Borig : FourComp M (Fin 3) :=
    uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
  have hrm := solutionRm04CompInFrame_fixed_frame_evolution T hT S hS hdim basisAt
  let roughLapD : FourComp M (Fin 3) := fun t x a b c d =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l * roughLapRm04 t x i j k l
  let Bpull : FourComp M (Fin 3) := fun t x a b c d =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l * Borig t x i j k l
  have hlap : UhlenbeckLaplacianPullbackComponents iota roughLapRm04 roughLapD := by
    intro t x a b c d
    rfl
  have hB : UhlenbeckPullbackFourComponents iota Borig Bpull := by
    intro t x a b c d
    rfl
  have hU : UhlenbeckCurvatureEvolutionInFrameOn (D := D)
      (pulledRmComp S basisAt iota) roughLapD Bpull := by
    exact uhlenbeckCurvatureEvolutionInFrameOn_of_ricciFlow (D := D) iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (pulledRmComp S basisAt iota) roughLapRm04 roughLapD Borig Bpull
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a))
      hiotaODE (pulledRmComp_pullback (I := I) (M := M) hT S basisAt iota) hlap hB hrm
  have hU_deriv : ∀ (t : ℝ) (ht : t ∈ D.regular) (x : M) (a b c d : Fin 3),
      HasDerivAt (fun s : ℝ => pulledRmComp S basisAt iota s x a b c d)
        (uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d) t := by
    intro t ht x a b c d
    have h := hU ⟨t, ht⟩ x a b c d
    exact h.hasDerivAt (D.regular_mem_nhds ht)
  refine ⟨?scalarTimeContinuousWithinAt, ?scalarSliceSmooth, ?equation⟩
  · intro ν t ht x hflat
    have hAcomp : ∀ ij : Fin 3 × Fin 3,
        ContinuousOn (fun s : ℝ => (A s x).ofLp ij) (Set.Icc 0 T) := by
      intro ij
      have h := fiberRegion_pulledComponent_continuousOn_time (I := I) (M := M) hT S hS basisAt iota
        hiotaCont x (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2 (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1
      change ContinuousOn
        (fun s : ℝ ↦ pulledRmComp S basisAt iota s x
          (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2
          (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1) (Set.Icc 0 T)
      exact h
    have hsum : ContinuousOn (fun s : ℝ => ∑ ij : Fin 3 × Fin 3,
        (A s x).ofLp ij * (w x (ν x)).ofLp ij) (Set.Icc 0 T) := by
      refine continuousOn_finsetSum Finset.univ ?_
      intro ij _
      exact (hAcomp ij).mul continuousOn_const
    have hinner_cont : ContinuousOn (fun s : ℝ => inner ℝ (A s x) (w x (ν x))) (Set.Icc 0 T) := by
      have hEq : (fun s : ℝ => inner ℝ (A s x) (w x (ν x))) =
          fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * (w x (ν x)).ofLp ij := by
        funext s
        rw [PiLp.inner_apply]
        simp [inner, mul_comm]
      simpa [hEq] using hsum
    have hmain : ContinuousOn (fun s : ℝ => bundleInnerScalarization u ν s x) (Set.Icc 0 T) := by
      have hfun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
          fun s : ℝ => 4 * inner ℝ (A s x) (w x (ν x)) := by
        funext s
        unfold bundleInnerScalarization
        rw [hscalar_eq s x (ν x)]
      rw [hfun]
      exact hinner_cont.const_mul 4
    change ContinuousWithinAt (fun s : ℝ ↦ bundleInnerScalarization u ν s x)
      (Set.Icc 0 T) t
    exact hmain.continuousWithinAt ht
  · intro ν t ht x hflat
    rcases hflat with ⟨η, nablaη, nabla2η, basis, hOrth, heqν, hη, h2η, hflat1, hflat2⟩
    have hlocal : (fun y : M => bundleInnerScalarization u ν t y) =ᶠ[𝓝 x]
        fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y) := by
      filter_upwards [heqν] with y hy
      unfold bundleInnerScalarization
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (u t y) (ν y)]
      have hiso := fiberInner_compUhlenbeck_isometry (I := I) (M := M) hT S basisAt iota hiota0 hgram
        horth0 ht y (S.base.rm04 t y) (η y)
      have hu : u t y = (S.base.rm04 t y).compContinuousLinearMap
          (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt y) iota t) := rfl
      rw [hu, hy]
      simpa [uhlenbeckPullbackTensorAt] using hiso
    have hsm : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x :=
      (inner0S_contMDiff (I := I) (S.base.metric t) (S.base.rm04 t) η).contMDiffAt
    exact hsm.congr_of_eventuallyEq hlocal
  · intro ν t ht x hflat
    rcases hflat with ⟨η, nablaη, nabla2η, basis, hOrth, heqν, hη, h2η, hflat1, hflat2⟩
    let wv : EuclideanSpace ℝ (Fin 3 × Fin 3) := w x (ν x)
    have hscalar_fun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
        fun s : ℝ => 4 * inner ℝ (A s x) wv := by
      funext s
      unfold bundleInnerScalarization
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x (u s x) (ν x)]
      have hmain := pulledScalarization_eq (I := I) (S.base.metric 0) S basisAt iota s x (horth0 x)
        (hAlg s x) (ν x)
      simpa [A, w, wv, u] using hmain
    have hAderiv_comp : ∀ ij : Fin 3 × Fin 3,
        HasDerivAt (fun s : ℝ => (A s x).ofLp ij)
          ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
            (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) t := by
      intro ij
      let a : Fin 3 := (bivectorIndex3 ij.1).1
      let b : Fin 3 := (bivectorIndex3 ij.1).2
      let c : Fin 3 := (bivectorIndex3 ij.2).2
      let d : Fin 3 := (bivectorIndex3 ij.2).1
      have hd := hU_deriv t ht x a b c d
      have hA : (fun s : ℝ => (A s x).ofLp ij) = fun s : ℝ => pulledRmComp S basisAt iota s x a b c d := by
        funext s
        simp [A, uhlenbeckCurvatureOperatorMatrix, a, b, c, d]
      have hrhs : uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d =
          (uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
            (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij := by
        simp [uhlenbeckCurvatureEvolutionRHSInFrame, uhlenbeckCurvatureOperatorMatrix,
          uhlenbeckCurvatureOperatorReaction, a, b, c, d]
        ring
      rw [hA]
      exact hd.congr_deriv hrhs
    have hscalar_deriv : HasDerivAt (fun s : ℝ => 4 * inner ℝ (A s x) wv)
        (4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
            uhlenbeckCurvatureOperatorReaction Bpull t x) wv) t := by
      have hinner : HasDerivAt (fun s : ℝ => inner ℝ (A s x) wv)
          (inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
            uhlenbeckCurvatureOperatorReaction Bpull t x) wv) t := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * wv.ofLp ij)
            (∑ ij : Fin 3 × Fin 3,
              ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) t := by
          have hraw : HasDerivAt (fun s : ℝ => ∑ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
                (A s x).ofLp ij * wv.ofLp ij)
              (∑ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
                ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                  (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) t := by
            exact HasDerivAt.sum (u := Finset.univ) (fun ij hij => (hAderiv_comp ij).mul_const (wv.ofLp ij))
          simpa using hraw
        have hinner_eq : (fun s : ℝ => inner ℝ (A s x) wv) =
            fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * wv.ofLp ij := by
          funext s
          rw [PiLp.inner_apply]
          simp [inner, mul_comm]
        have hderiv_eq : (∑ ij : Fin 3 × Fin 3,
              ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) =
            inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
              uhlenbeckCurvatureOperatorReaction Bpull t x) wv := by
          rw [PiLp.inner_apply]
          simp [inner, mul_comm]
        simpa [hinner_eq, hderiv_eq] using hsum
      simpa [mul_add] using hinner.const_mul 4
    have hlapAt : laplacianAt (I := I) (flowG (I := I) S) t
          (bundleInnerScalarization u ν t) x =
        4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x) wv := by
      have hlocal : (fun y : M => bundleInnerScalarization u ν t y) =ᶠ[𝓝 x]
          fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y) := by
        filter_upwards [heqν] with y hy
        unfold bundleInnerScalarization
        rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (u t y) (ν y)]
        have hiso := fiberInner_compUhlenbeck_isometry (I := I) (M := M) hT S basisAt iota hiota0 hgram
          horth0 (D.regular_subset ht) y (S.base.rm04 t y) (η y)
        have hu : u t y = (S.base.rm04 t y).compContinuousLinearMap
            (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt y) iota t) := rfl
        rw [hu, hy]
        simpa [uhlenbeckPullbackTensorAt] using hiso
      have hsm : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x :=
        (inner0S_contMDiff (I := I) (S.base.metric t) (S.base.rm04 t) η).contMDiffAt
      have hsm' : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (bundleInnerScalarization u ν t) x := hsm.congr_of_eventuallyEq hlocal
      have hlap0 : laplacian (I := I) ((flowG (I := I) S).connection t) ((flowG (I := I) S).metric t)
            (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x =
          inner0S (I := I) (S.base.metric t) x 4
            (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S t 2 x)) (η x) := by
        have hA1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
            (S.base.connection t) (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) := by
          simpa [nablaKRm04Field_zero] using (nablaKRm04Field_realizes (I := I) S t 0)
        have hA2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
            (S.base.connection t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2) := by
          simpa using (nablaKRm04Field_realizes (I := I) S t 1)
        have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis
            (identityInvMetric (Idx := Fin 3)) := by
          exact Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
            (S.base.metric t) basis (by
              intro i j
              simpa [delta3] using hOrth i j)
        have hlap1 := laplacianAt_inner0S_eq_inner_roughLap_flowG_of_flat (I := I) (M := M) S
          (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2)
          η nablaη nabla2η hA1 hA2 hη h2η basis (identityInvMetric (Idx := Fin 3)) hinv
          hflat1 hflat2
        simpa [laplacianAt] using hlap1
      have hlap1 : laplacian (I := I) ((flowG (I := I) S).connection t) ((flowG (I := I) S).metric t)
          (bundleInnerScalarization u ν t) x =
          inner0S (I := I) (S.base.metric t) x 4
            (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S t 2 x)) (η x) := by
        exact laplacian_congr_of_eventuallyEq (I := I) ((flowG (I := I) S).connection t)
          ((flowG (I := I) S).metric t) hsm' hsm hlocal |>.trans hlap0
      let R : Tensor04At (I := I) (M := M) x :=
        metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
          (nablaKRm04Field (I := I) S t 2 x)
      have hR : R ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberRegion_roughLapRm04_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) hT S t x basis
      have hcomp : ∀ a b c d : Fin 3,
          roughLapD t x a b c d = tensor04StandardAt (I := I) (M := M)
            (uhlenbeckPullbackTensorAt basisAt iota t x R)
            (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
        intro a b c d
        calc
          roughLapD t x a b c d
              = uhlenbeckPullbackRmInFrame iota roughLapRm04 t x a b c d := rfl
          _ = uhlenbeckPullbackRmInFrame iota
                (fun s y a' b' c' d' =>
                  metricTraceFirstTwo0SAt (I := I) (S.base.metric s) (nablaKRm04Field (I := I) S s 2 y)
                    (vec4 (I := I) (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d')))
                t x a b c d := rfl
          _ = uhlenbeckPullbackRmInFrame iota
                (fun s y a' b' c' d' =>
                  tensor04StandardAt (I := I) (M := M)
                    (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                      (nablaKRm04Field (I := I) S s 2 y))
                    (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                t x a b c d := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro l _
                simpa using (congrArg (fun z : ℝ => iota t x a i * iota t x b j * iota t x c k * iota t x d l * z)
                  (fiberRegion_roughLapRm04_component_eq (I := I) (M := M) hT S basisAt x basis hOrth i j k l))
          _ = tensor04StandardAt (I := I) (M := M) (uhlenbeckPullbackTensorAt basisAt iota t x R)
                (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
                rw [show uhlenbeckPullbackRmInFrame iota
                      (fun s y a' b' c' d' =>
                        tensor04StandardAt (I := I) (M := M)
                          (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                            (nablaKRm04Field (I := I) S s 2 y))
                          (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                      t x a b c d =
                    uhlenbeckPullbackRmInFrame iota
                      (fun s y a' b' c' d' =>
                        tensor04StandardAt (I := I) (M := M) R
                          (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                      t x a b c d by
                    unfold uhlenbeckPullbackRmInFrame
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                    simp [R]]
                exact (fiberRegion_pulledTensor_apply_basis (I := I) (M := M) R basisAt iota t a b c d).symm
      have hRalg : uhlenbeckPullbackTensorAt basisAt iota t x R ∈
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
          (uhlenbeckEndomorphismAt (basisAt x) iota t) ⟨R, hR⟩
      have hiso := fiberInner_compUhlenbeck_isometry (I := I) (M := M) hT S basisAt iota hiota0 hgram
        horth0 (D.regular_subset ht) x R (η x)
      have hνx : ν x = uhlenbeckPullbackTensorAt basisAt iota t x (η x) := by
        exact heqν.self_of_nhds
      have hscal := fiberRegion_pulledTensor_scalarization_eq (I := I) (M := M)
        basisAt (S.base.metric 0) iota t x (horth0 x) R hRalg (ν x)
      have hmat : uhlenbeckCurvatureOperatorMatrix
            (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
              (uhlenbeckPullbackTensorAt basisAt iota t' x' R)
              (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x =
          uhlenbeckCurvatureOperatorMatrix roughLapD t x := by
        unfold uhlenbeckCurvatureOperatorMatrix
        apply congrArg
        funext ij
        exact (hcomp (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2 (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1).symm
      calc
        laplacianAt (I := I) (flowG (I := I) S) t (bundleInnerScalarization u ν t) x
            = inner0S (I := I) (S.base.metric t) x 4 R (η x) := hlap1
        _ = inner0S (I := I) (S.base.metric 0) x 4 (uhlenbeckPullbackTensorAt basisAt iota t x R) (ν x) := by
              calc
                inner0S (I := I) (S.base.metric t) x 4 R (η x)
                    = inner0S (I := I) (S.base.metric 0) x 4
                        (uhlenbeckPullbackTensorAt basisAt iota t x R)
                        (uhlenbeckPullbackTensorAt basisAt iota t x (η x)) := by
                          simpa [uhlenbeckPullbackTensorAt] using hiso.symm
                _ = inner0S (I := I) (S.base.metric 0) x 4
                      (uhlenbeckPullbackTensorAt basisAt iota t x R) (ν x) := by
                      rw [hνx]
        _ = 4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix
              (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
                (uhlenbeckPullbackTensorAt basisAt iota t' x' R)
                (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x)
              (regionSupportVector (I := I) (S.base.metric 0) basisAt x (ν x)) := hscal
        _ = 4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x) wv := by
              rw [hmat]
    have hsource : fiberRegionSource hT (I := I) (M := M) S basisAt x (u t x) (ν x) =
        4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean (A t x)) wv := by
      unfold fiberRegionSource
      have hmain := regionSource_at_pulled_eq (I := I) (S.base.metric 0) S basisAt iota t x
        (hAlg t x) (ν x)
      simpa [A, w, wv, u] using hmain
    have hreaction : uhlenbeckCurvatureOperatorReaction Bpull t x =
        hamiltonIveyMatrixReactionEuclidean (A t x) := by
      simpa [A, Bpull, Borig, uhlenbeckPullbackRmInFrame] using
        (fiberRegion_reaction_eq_reactionState (I := I) (M := M) hT S basisAt iota
          hiota0 hgram hdim horth0 (D.regular_subset ht) x)
    have htarget : laplacianAt (I := I) (flowG (I := I) S) t (bundleInnerScalarization u ν t) x +
          fiberRegionSource hT (I := I) (M := M) S basisAt x (u t x) (ν x) =
        4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
          hamiltonIveyMatrixReactionEuclidean (A t x)) wv := by
      rw [hlapAt, hsource]
      simp [inner_add_left, mul_add]
    have hfun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
        fun s : ℝ => 4 * inner ℝ (A s x) wv := by
      funext s
      unfold bundleInnerScalarization
      rw [hscalar_eq s x (ν x)]
    have hderiv' : HasDerivAt (fun s : ℝ => 4 * inner ℝ (A s x) wv)
        (4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
          hamiltonIveyMatrixReactionEuclidean (A t x)) wv) t := by
      simpa [hreaction] using hscalar_deriv
    simpa [u, hfun] using (hderiv'.congr_deriv htarget.symm)
end Helpers

section FlatSectionHelpers

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem hamiltonIveyConvexMatrixRegionSupportEuclidean_conj
    (K τ : ℝ) (M O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * O.transpose = 1) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (Matrix.frobeniusEuclidean (O.transpose * M * O)) =
      hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (Matrix.frobeniusEuclidean M) := by
  unfold hamiltonIveyConvexMatrixRegionSupportEuclidean
  have heig := EuclideanSpace.symmetricMatrix_eigenvalues₀_conj M O hO
  simp_rw [heig]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem regionNormalDirections_conj_scale_condition
    {M O : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hO : O * O.transpose = 1)
    (hM : (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ 0 < 0 ∨
      EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) = 0) :
    (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ 0 < 0 ∨
      EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O))) = 0 := by
  have hSM : EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O))) =
      ρ • (O.transpose * EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) * O) := by
    calc
      EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O)))
          = ρ • EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean (O.transpose * M * O)) := by
              rw [map_smul, EuclideanSpace.symmetricMatrix_smul]
      _ = ρ • (O.transpose * EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) * O) := by
              rw [EuclideanSpace.symmetricMatrix_conj]
  rcases hM with hneg | hzero
  · by_cases hρ₀ : ρ = 0
    · subst ρ
      right
      rw [hSM]
      simp
    · left
      have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ₀)
      have hB : (O.transpose * EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) * O).IsHermitian := by
        have hc : (O.conjTranspose * EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) * O).IsHermitian :=
          Matrix.isHermitian_conjTranspose_mul_mul O (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M))
        simpa using hc
      have hρB : (ρ • (O.transpose * EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean M) * O)).IsHermitian := by
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_smul]
        rw [hB]
        simp [star_trivial]
      have hMain1 : (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ =
          hρB.eigenvalues₀ := by
        exact Matrix.IsHermitian.eigenvalues₀_eq_of_charpoly_eq
          (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O)))) hρB
          (by
            rw [hSM])
      have hMain2 : hρB.eigenvalues₀ = ρ • hB.eigenvalues₀ :=
        Matrix.IsHermitian.eigenvalues₀_smul_of_nonneg (hA := hB) hρ hρB
      have hMain3 : ρ • hB.eigenvalues₀ =
          ρ • (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ := by
        have hconj : hB.eigenvalues₀ = (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ :=
          hB.eigenvalues₀_eq_of_charpoly_eq
            (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M))
            (Matrix.charpoly_conj_of_mul_eq_one hO)
        rw [show hB.eigenvalues₀ = (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ from hconj]
      have hMain : (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ =
          ρ • (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ :=
        hMain1.trans (hMain2.trans hMain3)
      rw [hMain]
      have hlt : ρ * (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean M)).eigenvalues₀ 0 < 0 :=
        mul_neg_of_pos_of_neg hρpos hneg
      simpa using hlt
  · right
    rw [hSM, hzero]
    simp

end FlatSectionHelpers
section FlatSectionProjection

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem algebraicCurvatureTensorProjection_compUhlenbeck_commute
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
    (A : Tensor04At (I := I) (M := M) x) :
    (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
        (A.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))
      : Tensor04At (I := I) (M := M) x) =
      ContinuousMultilinearMap.compContinuousLinearMap
        (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
        (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t) := by
  classical
  let U : TangentSpace I x →L[ℝ] TangentSpace I x := uhlenbeckEndomorphismAt (basisAt x) iota t
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    LinearEquiv.ofBijective U.toLinearMap (uhlenbeckEndomorphism_invertible hT S basisAt iota hiota0 hgram ht x)
  exact algebraicCurvatureTensorProjection_comp_of_inner_eq (S.base.metric t) (S.base.metric 0)
    U e.symm.toContinuousLinearMap e.symm_apply_apply
    (fiberInner_compUhlenbeck_isometry hT S basisAt iota hiota0 hgram horth0 ht x) A

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem regionProjMatrix_uhlenbeckPullback_eq_moving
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
    (A : Tensor04At (I := I) (M := M) x) :
    fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x)
        (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x A) =
      fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t)
        (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x) A := by
  unfold fiberHamiltonIveyProjectedMatrix
  let pt : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A
  let p0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
      (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x A)
  let u : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := ⟨
    ContinuousMultilinearMap.compContinuousLinearMap
      (pt : Tensor04At (I := I) (M := M) x)
      (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t),
    compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
      (uhlenbeckEndomorphismAt (basisAt x) iota t) pt⟩
  have hproj := algebraicCurvatureTensorProjection_compUhlenbeck_commute
    (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x A
  have hpu : p0 = u := by
    apply Subtype.ext
    simpa [p0, u, pt, uhlenbeckPullbackTensorAt] using hproj
  change curvatureOperatorMatrixAt (I := I) x (basisAt x) p0 = _
  rw [hpu]
  simpa [u, pt] using curvatureOperatorMatrixAt_compU_eq_moving
    (I := I) (M := M) hT S basisAt iota hiota0 hgram ht x
      (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A)

end FlatSectionProjection

section RadialTransportLinear

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space (TangentBundle I M)]

section TensorTransport

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportTensorExtension_regionProjMatrix_eq_conj
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → Real) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) (hy : y ∈ radialTransportSectionDomain (I := I) g p)
    (basis' : Module.Basis (Fin 3) Real (TangentSpace I y))
    (horth' : OrthonormalBasisAt (I := I) g y basis') :
    ∃ O : Matrix (Fin 3) (Fin 3) Real,
      O * O.transpose = 1 ∧
      fiberHamiltonIveyProjectedMatrix (I := I) g basis'
          (radialTransportTensorExtension g p basis η₀ W y) =
        (χ y) ^ 4 •
          (O.transpose * fiberHamiltonIveyProjectedMatrix (I := I) g basis η₀ * O) := by
  classical
  let basisY := basis.map (radialTransportLinearEquivAt g p y hy)
  have horthY : OrthonormalBasisAt (I := I) g y basisY :=
    orthonormalBasisAt_map_radialTransport g p y hy basis horth
  let O : Matrix (Fin 3) (Fin 3) Real :=
    bivectorFrameChangeMatrix (I := I) g basisY basis'
  have hO : O * O.transpose = 1 :=
    bivectorFrameChangeMatrix_mul_transpose_of_orthonormal
      (I := I) (M := M) g basisY basis' horthY horth'
  refine ⟨O, hO, ?_⟩
  let A₀ : algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    algebraicCurvatureTensorProjection (I := I) g p η₀
  let AY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    algebraicCurvatureTensorProjection (I := I) g y (radialTransportSectionTensor g p η₀ y)
  have hAY : (AY : Tensor04At (I := I) (M := M) y) =
      radialTransportSectionTensor g p
        (A₀ : Tensor04At (I := I) (M := M) p) y := by
    exact algebraicCurvatureTensorProjection_radialTransport_commute (I := I) g p
      (Module.finrank_eq_card_basis basis) η₀ y hy
  have hmatrixY : curvatureOperatorMatrixAt (I := I) y basisY AY =
      curvatureOperatorMatrixAt (I := I) p basis A₀ := by
    ext i j
    rw [show curvatureOperatorMatrixAt (I := I) y basisY AY i j =
        tensor04CurvatureOperatorMatrixAt (I := I) basisY
          (AY : Tensor04At (I := I) (M := M) y) i j by rfl]
    rw [hAY]
    simp only [tensor04CurvatureOperatorMatrixAt_apply]
    rw [radialTransportSectionTensor, dite_eq_left hy]
    change (A₀ : Tensor04At (I := I) (M := M) p)
        (fun a ↦ radialTransportInverseAt g p y hy
          (vec4 (basisY (bivectorIndex3 i).1) (basisY (bivectorIndex3 i).2)
            (basisY (bivectorIndex3 j).2) (basisY (bivectorIndex3 j).1) a)) =
      (A₀ : Tensor04At (I := I) (M := M) p)
        (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1))
    congr 1
    funext a
    fin_cases a <;>
      change radialTransportInverseAt g p y hy
        (radialTransportLinearMapAt g p y _) = _ <;>
      exact radialTransportInverseAt_left_inverse (I := I) g p y hy _
  have hconj : curvatureOperatorMatrixAt (I := I) y basis' AY =
      O.transpose * curvatureOperatorMatrixAt (I := I) y basisY AY * O := by
    rw [← tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
      (I := I) basis' AY]
    rw [← tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
      (I := I) basisY AY]
    simpa only [O] using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal
      (I := I) (M := M) g basisY basis' horthY AY
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  unfold fiberHamiltonIveyProjectedMatrix
  have hproj := congrArg Subtype.val
    ((algebraicCurvatureTensorProjection (I := I) g y).map_smul
      ((χ y) ^ 4) (radialTransportSectionTensor g p η₀ y))
  ext i j
  change tensor04StandardAt (I := I) (M := M)
      (algebraicCurvatureTensorProjection (I := I) g y
        ((χ y) ^ 4 • radialTransportSectionTensor g p η₀ y) :
          Tensor04At (I := I) (M := M) y) _ _ _ _ = _
  rw [hproj]
  change (χ y) ^ 4 * curvatureOperatorMatrixAt (I := I) y basis' AY i j = _
  rw [hconj, hmatrixY]
  rfl

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem fiberRegion_hasFlatSupportSectionsOn
    {T : Real} (hT : 0 < T) [I.Boundaryless]
    [T2Space (TangentBundle I M)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota 0 x a b)
    (K : Real) :
    (by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
          (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun _ ↦ inferInstance
      exact HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T)
        (V := fun x : M ↦ Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (fiberHamiltonIveyNormalDirections (I := I) (S.base.metric 0) basisAt)
        (fiberRegionSupport hT (I := I) (M := M) S basisAt K)) := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
      (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
      (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
    fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance
      (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun _ ↦ inferInstance
  refine ⟨?_⟩
  intro t ht x₀ ν' hν'
  let U : TangentSpace I x₀ →L[Real] TangentSpace I x₀ :=
    uhlenbeckEndomorphismAt (basisAt x₀) iota t
  let e : TangentSpace I x₀ ≃ₗ[Real] TangentSpace I x₀ :=
    LinearEquiv.ofBijective U.toLinearMap
      (uhlenbeckEndomorphism_invertible hT S basisAt iota hiota0 hgram ht x₀)
  let Uinv : TangentSpace I x₀ →L[Real] TangentSpace I x₀ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUinvU : ∀ v : TangentSpace I x₀, Uinv (U v) = v := by
    intro v
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  let η₀ : Tensor04At (I := I) (M := M) x₀ :=
    ν'.compContinuousLinearMap (fun _ : Fin 4 ↦ Uinv)
  have hpull : uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀ = ν' := by
    apply tensor0SSpace_ext 4 x₀
    intro v
    change ν' (fun a ↦ Uinv (U (v a))) = ν' v
    congr 1
    funext a
    exact hUinvU (v a)
  let basis : Module.Basis (Fin 3) Real (TangentSpace I x₀) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x₀
  have horth : OrthonormalBasisAt (I := I) (S.base.metric t) x₀ basis :=
    uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
      hT S basisAt iota hiota0 hgram x₀ (horth0 x₀) ht
  obtain ⟨χ, W, hsupport, hW, _⟩ :=
    exists_localized_radial_transport_sections (I := I) (S.base.metric t) x₀
      (fun i ↦ basis i)
  let η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    radialTransportTensorExtension (S.base.metric t) x₀ basis η₀ W
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.base.connection t) (∞ : WithTop ℕ∞) := by
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric t)
  let d : CanonicalSpatialDerivs0S (I := I) (M := M) (S.base.connection t) η :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M) (S.base.connection t) hcov η
  let ν : (x : M) → Tensor04At (I := I) (M := M) x := fun y ↦
    uhlenbeckPullbackTensorAt (I := I) basisAt iota t y (η y)
  refine ⟨ν, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨η, d.nablaA, d.nabla2A, basis, horth, ?_, d.first, d.second, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ ↦ rfl)
    · exact radialTransportTensorExtension_nabla_center_zero
        (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW d
    · exact radialTransportTensorExtension_metricTrace_center_zero
        (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW d
  · dsimp [ν, η]
    rw [radialTransportTensorExtension_initial
      (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW]
    exact hpull
  · intro y
    by_cases hχ : χ y = 0
    · have hηy : η y = 0 := by
        dsimp [η]
        rw [radialTransportTensorExtension_eq_smul
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y]
        simp [hχ]
      have hνy : ν y = 0 := by
        dsimp [ν]
        rw [hηy]
        apply tensor0SSpace_ext 4 y
        intro v
        rfl
      rw [hνy, fiberHamiltonIveyNormalDirections]
      right
      have hproj0 : (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y
          (0 : Tensor04At (I := I) (M := M) y) :
          Tensor04At (I := I) (M := M) y) = 0 := by
        exact congrArg Subtype.val
          ((algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y).map_zero)
      unfold fiberHamiltonIveyProjectedMatrix
      rw [show algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y
          (0 : Tensor04At (I := I) (M := M) y) = 0 by
        apply Subtype.ext
        exact hproj0]
      have hmatrix0 : curvatureOperatorMatrixAt (I := I) y (basisAt y)
          (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) = 0 := by
        ext i j
        rfl
      rw [hmatrix0]
      ext i j
      simp [EuclideanSpace.symmetricMatrix]
    · have hy : y ∈ radialTransportSectionDomain (I := I) (S.base.metric t) x₀ :=
        hsupport (subset_closure (show y ∈ Function.support (χ : M → Real) from hχ))
      let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) :=
        uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht y
      have horthY : OrthonormalBasisAt (I := I) (S.base.metric t) y basisY :=
        uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
          hT S basisAt iota hiota0 hgram y (horth0 y) ht
      obtain ⟨O, hO, hmatrix⟩ :=
        radialTransportTensorExtension_regionProjMatrix_eq_conj
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y hy basisY horthY
      have hpullY := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y)
      have hcenter := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀
      have hcenterEq : fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t) basis η₀ =
          fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' := by
        rw [← hpull]
        simpa [basis] using hcenter.symm
      have hmatrixTotal :
          fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
            (χ y) ^ 4 •
              (O.transpose *
                fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' * O) := by
        calc
          fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
              fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t) basisY (η y) := by
                simpa [ν, basisY] using hpullY
          _ = (χ y) ^ 4 •
                (O.transpose * fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t) basis η₀ * O) :=
              hmatrix
          _ = (χ y) ^ 4 •
                (O.transpose *
                  fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' * O) := by
              rw [hcenterEq]
      rw [fiberHamiltonIveyNormalDirections] at hν' ⊢
      simp only [Set.mem_ofPred_eq] at hν' ⊢
      have hρ : 0 ≤ (χ y) ^ 4 := pow_nonneg (χ.nonneg : 0 ≤ χ y) 4
      have hmain := regionNormalDirections_conj_scale_condition
        (M := fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν')
        (O := O) (ρ := (χ y) ^ 4) hρ hO hν'
      simpa only [hmatrixTotal] using hmain
  · intro y
    have hisoY := fiberInner_compUhlenbeck_isometry
      (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y) (η y)
    have hrad := radialTransportTensorExtension_inner_self_le
      (I := I) (S.base.metric t) x₀ (hdim x₀) basis horth η₀ χ W hsupport hW y
    have hiso0 := fiberInner_compUhlenbeck_isometry
      (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀ η₀
    have hinner : inner Real (ν y) (ν y) ≤ inner Real ν' ν' := by
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (ν y) (ν y)]
      rw [show inner0S (I := I) (S.base.metric 0) y 4 (ν y) (ν y) =
          inner0S (I := I) (S.base.metric t) y 4 (η y) (η y) by
        simpa [ν, uhlenbeckPullbackTensorAt] using hisoY]
      apply hrad.trans_eq
      calc
        inner0S (I := I) (S.base.metric t) x₀ 4 η₀ η₀ =
            inner0S (I := I) (S.base.metric 0) x₀ 4
              (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀)
              (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀) := by
                simpa [uhlenbeckPullbackTensorAt] using hiso0.symm
        _ = inner0S (I := I) (S.base.metric 0) x₀ 4 ν' ν' := by rw [hpull]
        _ = inner Real ν' ν' :=
          (tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x₀ ν' ν').symm
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (ν y), norm_nonneg ν']
  · have hevent : ∀ᶠ y in nhds x₀,
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t y (ν y) =
          fiberRegionSupport hT (I := I) (M := M) S basisAt K t x₀ ν' := by
      have hdomain : radialTransportSectionDomain (I := I) (S.base.metric t) x₀ ∈ nhds x₀ :=
        (radialTransportSectionDomain_isOpen (I := I) (S.base.metric t) x₀).mem_nhds
          (mem_radialTransportSectionDomain_self (I := I) (S.base.metric t) x₀)
      filter_upwards [χ.eventuallyEq_one, hdomain] with y hχ hy
      simp only [Pi.one_apply] at hχ
      let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) :=
        uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht y
      have horthY : OrthonormalBasisAt (I := I) (S.base.metric t) y basisY :=
        uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
          hT S basisAt iota hiota0 hgram y (horth0 y) ht
      obtain ⟨O, hO, hmatrix⟩ :=
        radialTransportTensorExtension_regionProjMatrix_eq_conj
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y hy basisY horthY
      have hpullY := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y)
      have hcenter := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀
      unfold fiberRegionSupport fiberHamiltonIveySupport
      rw [show fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
          fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t) basisY (η y) by
        simpa [ν, basisY] using hpullY]
      rw [hmatrix, hχ, one_pow, one_smul]
      rw [show fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric t) basis η₀ =
          fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' by
        rw [← hpull]
        simpa [basis] using hcenter.symm]
      rw [hamiltonIveyConvexMatrixRegionSupportEuclidean_conj K (max t 0)
        (fiberHamiltonIveyProjectedMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν') O hO]
    have hset : {y : M |
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t y (ν y) =
          fiberRegionSupport hT (I := I) (M := M) S basisAt K t x₀ ν'} ∈ nhds x₀ :=
      hevent
    obtain ⟨V, hVsub, hVopen, hx₀V⟩ := mem_nhds_iff.mp hset
    exact ⟨V, hVopen, hx₀V, fun y hy ↦ hVsub hy⟩

omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)] [I.Boundaryless]
    [SigmaCompactSpace M] in
private theorem fiberRegionPropagationOn_of_bundleMaximumPrinciple
    {T : Real} (hT : 0 < T) [I.Boundaryless] [CompactSpace M]
    [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota 0 x a b)
    {K : Real} (hK : 0 < K)
    (hinit : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈ fiberHamiltonIveyRegion basisAt K 0 x)
    (hsol : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
          (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun _ ↦ inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M ↦ Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota)) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberHamiltonIveyRegion basisAt K t x := by
  apply fiberRegionPropagationOn_of_flatSupport
    (I := I) (M := M) hT S hS hdim basisAt horth0 iota hiota0 hgram hK hinit hsol
  exact fiberRegion_hasFlatSupportSectionsOn
    (I := I) (M := M) hT S hdim basisAt horth0 iota hiota0 hgram K

end TensorTransport

end RadialTransportLinear

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem curvatureOperatorRegionPropagationOn_zero_of_initial_region
    {T : Real} (hT : 0 < T) [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    {K : Real} (hK : 0 < K)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric 0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric 0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K 0 T := by
  classical
  let : NeZero (Module.finrank Real E) := ⟨by
    intro hzero
    have hthree := hdim (Classical.choice (inferInstance : Nonempty M))
    have hthree' : Module.finrank Real E = 3 := by
      with_unfolding_all exact hthree
    omega⟩
  let basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x) :=
    fun x ↦ Classical.choose
      (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x (hdim x))
  have horth0 : ∀ x : M,
      OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x) := by
    intro x
    exact Classical.choose_spec
      (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x (hdim x))
  let iota : MatrixComp M (Fin 3) := intrinsicUhlenbeckIota hT S hS basisAt
  have hspec := intrinsicUhlenbeckIota_spec (I := I) (M := M) hT S hS basisAt
  have hiota0 : ∀ x : M, ∀ a k : Fin 3,
      iota 0 x a k = if a = k then 1 else 0 := by
    simpa [iota] using hspec.1
  have hiotaCont : ∀ x : M,
      ContinuousOn (fun t : Real ↦ iota t x) (Set.Icc 0 T) := by
    simpa [iota] using hspec.2.1
  have hiotaODE : BundleIsomorphismODEInFrameOn
      (D := RealTimeInterval.closed 0 T hT.le) iota
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a)) := by
    change FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (ricciOneUpCompInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a))
    change FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a))
    simpa only [iota] using hspec.2.2.1
  have hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a))
          iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a))
          iota 0 x a b := by
    simpa [iota] using hspec.2.2.2
  have hsol := fiber_region_heat_reaction_on (I := I) (M := M) hT S hS hdim
    basisAt horth0 iota hiota0 hgram hiotaCont hiotaODE
  have hinitFiber : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈
        fiberHamiltonIveyRegion basisAt K 0 x := by
    intro x
    rw [uhlenbeckPulledRm04At_zero_eq_rm04 S basisAt iota hiota0 x]
    exact ⟨metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric 0) x,
      hinit x (basisAt x) (horth0 x)⟩
  have hfiber := fiberRegionPropagationOn_of_bundleMaximumPrinciple
    (I := I) (M := M) hT S hS hdim basisAt horth0 iota hiota0 hgram hK hinitFiber hsol
  have hprop := curvatureOperatorRegionPropagationOn_of_fiberRegion_mem
    (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 hfiber
  simpa [curvatureOperatorRegionPropagationOn] using hprop

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem curvatureOperatorRegionPropagationOn_of_initial_region_aux
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 < T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric t0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
      let := hM
      intro t ht x
      exact isEmptyElim x
  | inr hM =>
      let := hM
      have hdimT : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3 := by
        intro x
        rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
        exact hdim
      let Sshift : SolutionOn (I := I) (M := M) (D.timeShift t0) := S.timeShift t0
      let D0 : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
      let S0 : SolutionOn (I := I) (M := M) D0 := Sshift.timeRestrict D0
      have hSshift : IsSolutionOn (I := I) Sshift := by
        exact isSolutionOn_timeShift (I := I) hS t0
      have hS0 : IsSolutionOn (I := I) S0 := by
        apply isSolutionOn_timeRestrict (I := I) hSshift
        · intro t ht
          change t + t0 ∈ D.carrier
          exact hslab ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · intro t ht
          change t + t0 ∈ D.regular
          exact hreg ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hinit0 : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
          OrthonormalBasisAt (I := I) (S0.base.metric 0) x basis →
            curvatureOperatorMatrixAt x basis
              ⟨S0.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S0.base.metric 0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0 := by
        intro x basis horth
        have horth' : OrthonormalBasisAt (I := I) (S.base.metric t0) x basis := by
          simpa [S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
            SolutionFamily.timeShift] using horth
        simpa [S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
          SolutionFamily.timeShift, SolutionFamily.rm04] using hinit x basis horth'
      have hprop0 := curvatureOperatorRegionPropagationOn_zero_of_initial_region
        (I := I) (M := M) hT S0 hS0 hdimT hK hinit0
      have hpropShift : curvatureOperatorRegionPropagationOn
          (I := I) (M := M) Sshift K 0 T := by
        unfold curvatureOperatorRegionPropagationOn at hprop0 ⊢
        exact hprop0
      exact curvatureOperatorRegionPropagationOn_timeShift
        (I := I) (M := M) S hpropShift

end DifferentialGeometry.PDE.RicciFlow

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem curvatureOperatorRegionPropagationOn_of_initial_region
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric t0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  rcases hT.eq_or_lt with hTzero | hTpos
  · subst T
    intro t ht x
    have htt : t = t0 := le_antisymm (by simpa only [add_zero] using ht.2) ht.1
    subst t
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (S.base.metric t0) x hdim
    exact ⟨basis, horth, by simpa only [sub_self] using hinit x basis horth⟩
  · let : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : IsManifold I 2 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : IsManifold I 3 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : SigmaCompactSpace M := CompactSpace.sigmaCompact
    exact curvatureOperatorRegionPropagationOn_of_initial_region_aux
      (I := I) (M := M) S hS hTpos hK hslab hreg hdim hinit

theorem curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  apply curvatureOperatorRegionPropagationOn_of_initial_region S hS hT hK hslab hreg hdim
  intro x basis horth
  exact curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
    S hK basis horth (hinit x)

theorem hamilton_ivey_pinching
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log ((-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) / K) +
            Real.log (1 + 2 * K * (t - t0)) - 3)) := by
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    (I := I) (M := M) S hS hT hK hslab hreg hdim hinit
  exact hamilton_ivey_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hprop

theorem hamilton_ivey_pinching_k_one
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T : Real} (hT : 0 ≤ T)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ 1) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 / (1 + 4 * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) +
            Real.log (1 + 2 * (t - t0)) - 3)) := by
  have hmain := hamilton_ivey_pinching (I := I) (M := M) S hS hT
    (by norm_num : 0 < (1 : Real)) hslab hreg hdim hinit
  constructor
  · intro t ht x
    have h := hmain.1 t ht x
    norm_num at h ⊢
    simpa [one_mul] using h
  · intro t ht x hneg
    have h := hmain.2 t ht x hneg
    norm_num at h ⊢
    simpa [one_mul] using h

theorem hamilton_ivey_asymptotic_pinching
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K delta : Real} (hT : 0 ≤ T) (hK : 0 < K) (hdelta : 0 < delta)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩) ≤
        delta * S.scalar t x +
          2 * delta * K * Real.exp (2 + (2 * delta)⁻¹) /
            (1 + 2 * K * (t - t0)) := by
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    (I := I) (M := M) S hS hT hK hslab hreg hdim hinit
  exact hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hdelta hprop

end DifferentialGeometry.PDE.RicciFlow

end
