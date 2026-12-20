/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Support
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBasis
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import Mathlib.Basic.Real.Pointwise

/-! # Hamilton–Ivey support on the full tensor fiber

A normal enters through its orthogonal projection to algebraic curvature
tensors. In orthonormal coordinates the values of its pairing on the fiber
are precisely four times the values of the matrix pairing. Thus the same
projection gives both the domain of finite support and the support function.
-/
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

def fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {A | ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
    curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈ hamiltonIveyConvexMatrixRegion K τ}

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (A : Tensor04At (I := I) (M := M) x) :
    A ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
        curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈
          hamiltonIveyConvexMatrixRegion K τ := by
  rfl

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_eq_inter_preimage_euclidean
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) :
    fiberHamiltonIveyRegion basisAt K τ x =
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
          Set (Tensor04At (I := I) (M := M) x)) ∩
        (fun A : Tensor04At (I := I) (M := M) x =>
          Matrix.frobeniusEuclidean
            (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)) ⁻¹'
          hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  ext A
  rw [Set.mem_inter_iff, Set.mem_preimage, mem_fiberHamiltonIveyRegion]
  constructor
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      LinearIsometryEquiv.symm_apply_apply,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)]
    exact hmat
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      LinearIsometryEquiv.symm_apply_apply,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)] at hmat
    exact hmat

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem convex_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    Convex ℝ (fiberHamiltonIveyRegion basisAt K τ x) := by
  let f : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        Matrix.frobeniusEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [Matrix.frobeniusEuclidean_apply, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [Matrix.frobeniusEuclidean_apply, tensor04CurvatureOperatorMatrixAt] }
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact (Submodule.convex
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)).inter
      (Convex.linear_preimage
        (convex_hamiltonIveyConvexMatrixRegionEuclidean hK hτ) f)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem zero_mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (0 : Tensor04At (I := I) (M := M) x) ∈
      fiberHamiltonIveyRegion basisAt K τ x := by
  refine (mem_fiberHamiltonIveyRegion basisAt K τ x 0).2 ⟨by simp, ?_⟩
  change curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
    hamiltonIveyConvexMatrixRegion K τ
  have hzero : curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) = 0 := by
    ext i j
    change (0 : Tensor04At (I := I) (M := M) x) _ = 0
    exact Tensor0SSpace.zero_apply 4 x _
  rw [hzero]
  exact zero_mem_hamiltonIveyConvexMatrixRegion hK hτ

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem nonempty_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (fiberHamiltonIveyRegion basisAt K τ x).Nonempty := by
  exact ⟨0, zero_mem_fiberHamiltonIveyRegion basisAt hK hτ x⟩

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem isClosed_fiberHamiltonIveyRegion
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (x : M) :
    @IsClosed (Tensor04At (I := I) (M := M) x)
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ
        (Tensor04At (I := I) (M := M) x) _ _ _
          (tensor0SMetricData (I := I) g x 4).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fiberHamiltonIveyRegion basisAt K τ x) := by
  let metricNorm : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ
      (Tensor04At (I := I) (M := M) x) _ _ _
        (tensor0SMetricData (I := I) g x 4).toCore
  let metricTopology : TopologicalSpace (Tensor04At (I := I) (M := M) x) :=
    metricNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let L : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        Matrix.frobeniusEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [Matrix.frobeniusEuclidean_apply, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [Matrix.frobeniusEuclidean_apply, tensor04CurvatureOperatorMatrixAt] }
  have hAlgebraic : @IsClosed (Tensor04At (I := I) (M := M) x) metricTopology
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
        Set (Tensor04At (I := I) (M := M) x)) := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @Submodule.closed_of_finiteDimensional ℝ
      (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
        metricTopology inferInstance inferInstance inferInstance inferInstance
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) inferInstance
  have hL : @Continuous (Tensor04At (I := I) (M := M) x)
      (EuclideanSpace ℝ (Fin 3 × Fin 3)) metricTopology inferInstance L := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @LinearMap.continuous_of_finiteDimensional ℝ inferInstance
      (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance metricTopology inferInstance inferInstance
      (EuclideanSpace ℝ (Fin 3 × Fin 3))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance L
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact hAlgebraic.inter
    ((isClosed_hamiltonIveyConvexMatrixRegionEuclidean hK).preimage hL)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (K τ : ℝ) :
    (fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
      Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
        (A : Tensor04At (I := I) (M := M) x))) ''
      ((fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        (A : Tensor04At (I := I) (M := M) x)) ⁻¹'
        fiberHamiltonIveyRegion (I := I) basisAt K τ x)
    = hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  classical
  ext q
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [Set.mem_preimage] at hA
    rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean] at hA
    exact hA.2
  · intro hq
    have hsymm : (Matrix.frobeniusEuclidean.symm q).IsSymm := by
      have hherm := ((mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ q).mp hq).1
      simpa [Matrix.IsSymm] using hherm.eq
    let A₀ : Tensor04At (I := I) (M := M) x :=
      fiberOperatorTensor (I := I) g (basisAt x) (Matrix.frobeniusEuclidean.symm q)
    have hA₀ : A₀ ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      fiberOperatorTensor_mem_algebraic (I := I) g (basisAt x) hsymm
    have hmat : tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀ =
        Matrix.frobeniusEuclidean.symm q := by
      exact tensor04CurvatureOperatorMatrixAt_fiberOperatorTensor
        (I := I) g (basisAt x) horth (Matrix.frobeniusEuclidean.symm q)
    refine ⟨⟨A₀, hA₀⟩, ?_, ?_⟩
    · rw [Set.mem_preimage]
      rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
      constructor
      · exact hA₀
      · change Matrix.frobeniusEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) ∈
            hamiltonIveyConvexMatrixRegionEuclidean K τ
        rw [hmat]
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact hq
    · change Matrix.frobeniusEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) = q
      rw [hmat]
      exact Matrix.frobeniusEuclidean.apply_symm_apply q

/-- Matrix of the metric projection onto algebraic curvature tensors. -/
noncomputable def fiberHamiltonIveyProjectedMatrix
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (ν : Tensor04At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) Real :=
  curvatureOperatorMatrixAt (I := I) x basis (algebraicCurvatureTensorProjection (I := I) g x ν)

noncomputable def fiberHamiltonIveySupport
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
    (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν))

def fiberHamiltonIveyNormalDirections
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {ν | (EuclideanSpace.symmetricMatrix_isHermitian (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν))).eigenvalues₀ 0 < 0 ∨
    EuclideanSpace.symmetricMatrix (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν)) = 0}

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyProjectedMatrix_eq_curvatureOperatorMatrixAt
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    fiberHamiltonIveyProjectedMatrix (I := I) g basis A =
      curvatureOperatorMatrixAt (I := I) x basis ⟨A, hA⟩ := by
  unfold fiberHamiltonIveyProjectedMatrix
  have heq : algebraicCurvatureTensorProjection (I := I) g x A = ⟨A, hA⟩ := by
    apply Subtype.ext
    exact algebraicCurvatureTensorProjection_eq_self (I := I) g x hA
  rw [heq]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {q : Tensor04At (I := I) (M := M) x}
    (hq : q ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 q ν =
      4 * inner ℝ (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g basis ν))
        (Matrix.frobeniusEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨q, hq⟩)) := by

  rw [inner0S_symm (I := I) (s := 4) g x q ν]
  have h := inner0S_algebraic_eq_four_mul_matrixInner (I := I) g x basis horth
    (algebraicCurvatureTensorProjection (I := I) g x ν) ⟨q, hq⟩
  rw [algebraicCurvatureTensorProjection_inner,
    tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt,
    tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt] at h
  exact h

noncomputable def fiberHamiltonIveySupportDeriv
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * hamiltonIveyConvexMatrixRegionSupportDeriv K τ
    (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν))

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveySupport_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (x : M) (ν : Tensor04At (I := I) (M := M) x) :
    HasDerivAt (fun τ => fiberHamiltonIveySupport (I := I) g basisAt K τ x ν)
      (fiberHamiltonIveySupportDeriv (I := I) g basisAt K t x ν) t :=
  (hamiltonIveyConvexMatrixRegionSupportEuclidean_hasDerivAt hK ht _).const_mul 4

section Support

open scoped Pointwise

variable (g : SmoothRiemannianMetric I M)
  (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
  {K τ : ℝ} (x : M)
  (horth : OrthonormalBasisAt (I := I) g x (basisAt x))

include horth

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_pairing_values
    (K τ : ℝ) (ν : Tensor04At (I := I) (M := M) x) :
    {r : ℝ | ∃ q ∈ fiberHamiltonIveyRegion basisAt K τ x,
      r = inner0S (I := I) g x 4 q ν} =
    (4 : ℝ) • {r : ℝ | ∃ c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ,
      r = inner ℝ (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν)) c} := by
  rw [← fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal g x basisAt horth]
  have he (q : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
      inner0S (I := I) g x 4 q ν =
        4 * inner ℝ (Matrix.frobeniusEuclidean (fiberHamiltonIveyProjectedMatrix (I := I) g (basisAt x) ν))
          (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) q)) := by
    rw [tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt]
    exact inner0S_eq_four_mul_inner_fiberHamiltonIveyProjectedMatrix g x (basisAt x) horth q.2 ν
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    let Q : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := ⟨q, hq.1⟩
    exact ⟨_, ⟨_, ⟨Q, hq, rfl⟩, rfl⟩, (he Q).symm⟩
  · rintro ⟨_, ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, hQ, (he Q).symm⟩

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem mem_fiberHamiltonIveyNormalDirections_iff (hK : 0 < K) (hτ : 0 ≤ τ)
    (ν : Tensor04At (I := I) (M := M) x) :
    ν ∈ fiberHamiltonIveyNormalDirections (I := I) g basisAt x ↔
      BddAbove {r : ℝ | ∃ q ∈ fiberHamiltonIveyRegion basisAt K τ x,
        r = inner0S (I := I) g x 4 q ν} := by
  rw [fiberHamiltonIveyRegion_pairing_values g basisAt x horth,
    bddAbove_smul_iff_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ _).symm

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveySupport_eq_sSup (hK : 0 < K) (hτ : 0 ≤ τ)
    (ν : Tensor04At (I := I) (M := M) x) :
    fiberHamiltonIveySupport (I := I) g basisAt K τ x ν =
      sSup {r : ℝ | ∃ q ∈ fiberHamiltonIveyRegion basisAt K τ x,
        r = inner0S (I := I) g x 4 q ν} := by
  rw [fiberHamiltonIveyRegion_pairing_values g basisAt x horth,
    Real.sSup_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), fiberHamiltonIveySupport,
    hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction hK hτ]
  rfl

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_normal (hK : 0 < K) (hτ : 0 ≤ τ)
    {p ν : Tensor04At (I := I) (M := M) x}
    (hnormal : ∀ q ∈ fiberHamiltonIveyRegion basisAt K τ x,
      inner0S (I := I) g x 4 ν (q - p) ≤ 0) :
    ν ∈ fiberHamiltonIveyNormalDirections (I := I) g basisAt x := by
  rw [mem_fiberHamiltonIveyNormalDirections_iff g basisAt x horth hK hτ]
  refine ⟨inner0S (I := I) g x 4 ν p, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [inner0S_symm (I := I) (s := 4) g x q ν]
  apply sub_nonpos.mp
  have h := hnormal q hq
  unfold inner0S MetricFiberData.inner at h ⊢
  rwa [map_sub] at h

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_mem_iff_forall_support_le (hK : 0 < K) (hτ : 0 ≤ τ)
    (p : Tensor04At (I := I) (M := M) x) :
    p ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∀ ν ∈ fiberHamiltonIveyNormalDirections (I := I) g basisAt x,
        inner0S (I := I) g x 4 ν p ≤ fiberHamiltonIveySupport (I := I) g basisAt K τ x ν := by
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ _ _ _ _ (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let : CompleteSpace (Tensor04At (I := I) (M := M) x) := inferInstance
  have h := mem_iff_support_le (p := p)
    (isClosed_fiberHamiltonIveyRegion g basisAt (τ := τ) hK x)
    (nonempty_fiberHamiltonIveyRegion basisAt hK hτ x)
    (convex_fiberHamiltonIveyRegion basisAt hK hτ x)
  rw [h]
  refine forall_congr' fun ν => ?_
  rw [mem_fiberHamiltonIveyNormalDirections_iff g basisAt x horth hK hτ,
    fiberHamiltonIveySupport_eq_sSup g basisAt x horth hK hτ]
  have hcomm (q : Tensor04At (I := I) (M := M) x) :
      inner ℝ ν q = inner0S (I := I) g x 4 q ν := by
    rw [real_inner_comm]
    exact tensor0S_inner_eq_inner0S g x q ν
  unfold finiteSupportDirections supportFunction
  simp only [mem_ofPred_eq, hcomm, inner0S_symm (I := I) (s := 4) g x p ν]

end Support

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem infDist_fiberHamiltonIveyRegion_eq_two_mul_matrixInfDist_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
    letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
    Metric.infDist A (fiberHamiltonIveyRegion (I := I) basisAt K τ x) =
      2 * Metric.infDist
        (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let _ : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let C : Set (Tensor04At (I := I) (M := M) x) :=
    fiberHamiltonIveyRegion (I := I) basisAt K τ x
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    hamiltonIveyConvexMatrixRegionEuclidean K τ
  let m : Tensor04At (I := I) (M := M) x → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun B => Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) B)
  have himg : (fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        m (B : Tensor04At (I := I) (M := M) x)) ''
      ((fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        (B : Tensor04At (I := I) (M := M) x)) ⁻¹' C) = S := by
    simpa [C, S, m] using fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
      (I := I) g x basisAt horth K τ
  have hdist : ∀ (B : Tensor04At (I := I) (M := M) x),
      B ∈ C → dist A B = 2 * dist (m A) (m B) := by
    intro B hB
    have hBmem := hB
    change B ∈ fiberHamiltonIveyRegion (I := I) basisAt K τ x at hBmem
    rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean] at hBmem
    have hB' : B ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := hBmem.1
    have hd := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal (I := I) (M := M)
      g x (basisAt x) horth ⟨A, hA⟩ ⟨B, hB'⟩
    simpa [m] using hd
  have hS_ne : S.Nonempty := nonempty_hamiltonIveyConvexMatrixRegionEuclidean
  have hC_ne : C.Nonempty := by
    exact nonempty_fiberHamiltonIveyRegion (I := I) basisAt hK hτ x
  apply le_antisymm
  · have hle : ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3), q ∈ S →
        Metric.infDist A C ≤ 2 * dist (m A) q := by
      intro q hq
      have hq' : q ∈ (fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
            m (B : Tensor04At (I := I) (M := M) x)) ''
          ((fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
            (B : Tensor04At (I := I) (M := M) x)) ⁻¹' C) := by
        rwa [← himg] at hq
      rcases hq' with ⟨B, hBpre, hBq⟩
      have hBmem : (B : Tensor04At (I := I) (M := M) x) ∈ C := Set.mem_preimage.mp hBpre
      have hd := hdist (B : Tensor04At (I := I) (M := M) x) hBmem
      have hd' : dist A (B : Tensor04At (I := I) (M := M) x) = 2 * dist (m A) q := by
        simpa [hBq] using hd
      have h1 : Metric.infDist A C ≤ dist A (B : Tensor04At (I := I) (M := M) x) :=
        Metric.infDist_le_dist_of_mem hBmem
      have h1' : Metric.infDist A C ≤ 2 * dist (m A) q := by
        simpa [hd'] using h1
      exact h1'
    have h2 : (Metric.infDist A C) / 2 ≤ Metric.infDist (m A) S := by
      exact (Metric.le_infDist hS_ne).mpr (by
        intro q hq
        have hle' := hle q hq
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [mul_comm] using hle'))
    nlinarith
  · have hle : ∀ (B : Tensor04At (I := I) (M := M) x), B ∈ C →
        2 * Metric.infDist (m A) S ≤ dist A B := by
      intro B hB
      have hBsub : B ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        (mem_fiberHamiltonIveyRegion (I := I) basisAt K τ x B).mp hB |>.1
      have hBm : m B ∈ S := by
        exact (mem_fiberHamiltonIveyRegion (I := I) basisAt K τ x B).mp hB |>.2
      have hd := hdist B hB
      have h1 : Metric.infDist (m A) S ≤ dist (m A) (m B) :=
        Metric.infDist_le_dist_of_mem hBm
      nlinarith
    exact (Metric.le_infDist hC_ne).mpr hle

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixEuclidean_infDist_eq_of_orthonormal_bases
    (g : SmoothRiemannianMetric I M) (x : M)
    (b b' : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : OrthonormalBasisAt (I := I) g x b)
    (hb' : OrthonormalBasisAt (I := I) g x b')
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {K τ : ℝ} :
    Metric.infDist (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) =
    Metric.infDist (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)
  let O : Matrix (Fin 3) (Fin 3) ℝ := bivectorFrameChangeMatrix (I := I) g b b'
  have hconj : tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x) = O.transpose * Mat * O := by
    simpa [Mat, O] using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal (I := I) (M := M) g b b' hb A
  have hOorth : O * O.transpose = 1 := by
    simpa [O] using bivectorFrameChangeMatrix_mul_transpose_of_orthonormal (I := I) (M := M) g b b' hb hb'
  calc
    Metric.infDist (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ)
        = Metric.infDist (Matrix.frobeniusEuclidean Mat) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rfl
    _ = Metric.infDist (Matrix.frobeniusEuclidean (O.transpose * Mat * O)) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
          let e := Matrix.frobeniusEuclidean (m := Fin 3) (n := Fin 3)
          unfold hamiltonIveyConvexMatrixRegionEuclidean
          rw [e.symm.isometry.infDist_preimage_of_surjective e.symm.surjective,
            e.symm.isometry.infDist_preimage_of_surjective e.symm.surjective,
            LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
          exact (Matrix.infDist_traceRegion_orthogonal_conj _ Mat hOorth).symm
    _ = Metric.infDist (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
          (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rw [hconj]
end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
