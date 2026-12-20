/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Algebra.BigOperators.Tuple
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import ReasLib.Analysis.Matrix.SymmetricPart


open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]

noncomputable def tensor04CurvatureOperatorMatrixAt {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) Real :=
  fun i j =>
    tensor04StandardAt (I := I) (M := M) A
      (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] in
@[simp] theorem tensor04CurvatureOperatorMatrixAt_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x) (i j : Fin 3) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis A i j =
      tensor04StandardAt (I := I) (M := M) A
        (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
        (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1) := by
  rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] in
theorem tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis
        (A : Tensor04At (I := I) (M := M) x) =
      curvatureOperatorMatrixAt (I := I) x basis A := by
  rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] in
theorem tensor04CurvatureOperatorMatrixAt_sub {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A B : Tensor04At (I := I) (M := M) x) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis (A - B) =
      tensor04CurvatureOperatorMatrixAt (I := I) basis A -
        tensor04CurvatureOperatorMatrixAt (I := I) basis B := by
  ext i j
  unfold tensor04CurvatureOperatorMatrixAt
  change (A - B) (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1)) =
    A (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1)) -
    B (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1))
  exact Tensor0SSpace.sub_apply 4 x A B
    (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1))

omit [IsManifold I 1 M] [IsManifold I 2 M] in
/-- The metric pairing with an algebraic curvature tensor only needs the two
alternating symmetries of the second argument. In particular it applies to
products of two 2-forms, which need not satisfy the first Bianchi identity. -/
theorem inner0S_eq_four_mul_of_alternating
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (B : Tensor04At (I := I) (M := M) x)
    (hfirst : ∀ u v w z, tensor04StandardAt (I := I) B u v w z =
      -tensor04StandardAt (I := I) B v u w z)
    (hlast : ∀ u v w z, tensor04StandardAt (I := I) B u v w z =
      -tensor04StandardAt (I := I) B u v z w) :
    inner0S (I := I) g x 4 A.1 B =
      4 * (∑ p, ∑ q, curvatureOperatorMatrixAt (I := I) x basis A p q *
        tensor04CurvatureOperatorMatrixAt (I := I) basis B p q) := by
  rw [inner0S_identity_eq_sum (I := I) g x 4 basis
    (orthonormal_invBasis3 (I := I) g basis horth), Fintype.sum_fin_four]
  have comp (C : Tensor04At (I := I) (M := M) x) (i j k l : Fin 3) :
      component0S (I := I) basis C ![i, j, k, l] =
      tensor04StandardAt (I := I) C (basis i) (basis j) (basis k) (basis l) := by
    rw [component0S_apply, tensor04StandardAt_apply]
    congr 1
    funext a
    fin_cases a <;> rfl
  simp_rw [comp]
  have hA := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.2
  let X (C : Tensor04At (I := I) (M := M) x) (i j k l : Fin 3) :=
    tensor04StandardAt (I := I) C (basis i) (basis j) (basis k) (basis l)
  have hkl (i j : Fin 3) : ∑ k, ∑ l, X A.1 i j k l * X B i j k l =
      2 * ∑ q, X A.1 i j (bivectorIndex3 q).2 (bivectorIndex3 q).1 *
        X B i j (bivectorIndex3 q).2 (bivectorIndex3 q).1 := by
    rw [Finset.sum_comm]
    exact sum_skew_mul_skew (F := fun k l => X A.1 i j l k) (G := fun k l => X B i j l k)
      (fun k l => hA.2.1 _ _ _ _) (fun k l => hlast _ _ _ _)
  change ∑ i, ∑ j, ∑ k, ∑ l, X A.1 i j k l * X B i j k l = _
  simp_rw [hkl, ← Finset.mul_sum]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, Finset.sum_comm (f := fun p q =>
    curvatureOperatorMatrixAt (I := I) x basis A p q * tensor04CurvatureOperatorMatrixAt (I := I) basis B p q)]
  congr 1
  rw [← Fintype.sum_prod_type', Finset.sum_comm, Finset.mul_sum]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact sum_skew_mul_skew
    (F := fun i j => X A.1 i j (bivectorIndex3 q).2 (bivectorIndex3 q).1)
    (G := fun i j => X B i j (bivectorIndex3 q).2 (bivectorIndex3 q).1)
    (fun i j => hA.1 _ _ _ _) (fun i j => hfirst _ _ _ _)

omit [IsManifold I 1 M] [IsManifold I 2 M] in
theorem inner0S_algebraic_eq_four_mul_operatorInner
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * (∑ p : Fin 3, ∑ q : Fin 3,
        curvatureOperatorMatrixAt (I := I) x basis A p q *
          curvatureOperatorMatrixAt (I := I) x basis B p q) := by
  have h := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp B.2
  exact inner0S_eq_four_mul_of_alternating g x basis horth A B.1 h.1 h.2.1

private lemma matrixInner_eq_sum
    (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (Matrix.frobeniusEuclidean M) (Matrix.frobeniusEuclidean N) =
      ∑ p : Fin 3, ∑ q : Fin 3, M p q * N p q := by
  rw [Matrix.inner_frobeniusEuclidean (Matrix.frobeniusEuclidean M) N]
  rw [Fintype.sum_prod_type]
  simp [Matrix.frobeniusEuclidean_apply]

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem inner0S_algebraic_eq_four_mul_matrixInner
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * inner ℝ
        (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)))
        (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))) := by
  rw [inner0S_algebraic_eq_four_mul_operatorInner (I := I) g x basis horth, matrixInner_eq_sum]
  rfl

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
    letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
    dist (A : Tensor04At (I := I) (M := M) x) (B : Tensor04At (I := I) (M := M) x) =
      2 * dist
        (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)))
        (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))) := by
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let FA : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x))
  let FB : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))
  have hAlg : (A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
    exact Submodule.sub_mem (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A.2 B.2
  have hFA : FA - FB = Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
      ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))) := by
    dsimp [FA, FB]
    rw [← map_sub]
    rw [← tensor04CurvatureOperatorMatrixAt_sub (I := I) basis
      (A : Tensor04At (I := I) (M := M) x) (B : Tensor04At (I := I) (M := M) x)]
  have hnorm : ‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖ ^ 2 =
      (2 * ‖FA - FB‖) ^ 2 := by
    calc
      ‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖ ^ 2
          = normSq0S (I := I) g x 4
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)) := by
            exact tensor0S_norm_sq_eq_normSq0S (I := I) g x
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))
      _ = 4 * inner ℝ
            (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))))
            (Matrix.frobeniusEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)))) := by
            rw [normSq0S]
            exact inner0S_algebraic_eq_four_mul_matrixInner (I := I) (M := M) g x basis horth
              ⟨(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x), hAlg⟩
              ⟨(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x), hAlg⟩
      _ = 4 * inner ℝ (FA - FB) (FA - FB) := by
            rw [hFA]
      _ = (2 * ‖FA - FB‖) ^ 2 := by
            rw [show inner ℝ (FA - FB) (FA - FB) = ‖FA - FB‖ ^ 2 by
              rw [norm_sq_eq_re_inner (𝕜 := ℝ) (FA - FB)]
              simp]
            ring
  rw [dist_eq_norm, dist_eq_norm]
  have h := (sq_eq_sq_iff_abs_eq_abs (‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖) (2 * ‖FA - FB‖)).mp hnorm
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (FA - FB)))] at h
  exact h

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem curvatureOperatorMatrixAt_eq_zero_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hA : curvatureOperatorMatrixAt (I := I) x basis A = 0) :
    A = 0 := by
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  have h0 : Matrix.frobeniusEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) basis
        ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x)) = 0 := by
    ext ij
    simp [Matrix.frobeniusEuclidean_apply]
  have hA' : Matrix.frobeniusEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)) = 0 := by
    rw [tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt]
    rw [hA]
    exact map_zero _
  have h := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
    (I := I) (M := M) g x basis horth
    A (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
  rw [hA', h0] at h
  have hdist : dist (A : Tensor04At (I := I) (M := M) x)
      ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x) = 0 := by
    rw [h]
    simp
  exact Subtype.ext (dist_eq_zero.mp hdist)

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
