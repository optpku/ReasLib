/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Algebra.BigOperators.Bilinear
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import ReasLib.Analysis.Matrix.OrderedSpectrum


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M]

def bivectorIndex3 (i : Fin 3) : Fin 3 × Fin 3 :=
  if i = 0 then (0, 1) else if i = 1 then (0, 2) else (1, 2)

/-- Split the off-diagonal of a three-dimensional array into its three unordered pairs. -/
theorem sum_eq_bivectorSum {F : Fin 3 → Fin 3 → Real} (h : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = ∑ k, (F (bivectorIndex3 k).1 (bivectorIndex3 k).2 +
      F (bivectorIndex3 k).2 (bivectorIndex3 k).1) := by
  simp [Fin.sum_univ_three, bivectorIndex3, h]
  ring

/-- Restricting both alternating factors to the ordered pairs counts each product twice. -/
theorem sum_skew_mul_skew {F G : Fin 3 → Fin 3 → Real}
    (hF : ∀ i j, F i j = -F j i) (hG : ∀ i j, G i j = -G j i) :
    ∑ i, ∑ j, F i j * G i j = 2 * ∑ k,
      F (bivectorIndex3 k).1 (bivectorIndex3 k).2 *
      G (bivectorIndex3 k).1 (bivectorIndex3 k).2 := by
  rw [sum_eq_bivectorSum (F := fun i j => F i j * G i j)
    (fun i => by rw [show F i i = 0 by linarith [hF i i], zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hF (bivectorIndex3 k).2, hG (bivectorIndex3 k).2, neg_mul_neg, two_mul]

noncomputable def curvatureOperatorMatrixAt
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    Matrix (Fin 3) (Fin 3) Real :=
  fun i j =>
    tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
      (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_isHermitian
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (curvatureOperatorMatrixAt (I := I) x basis A).IsHermitian := by
  unfold curvatureOperatorMatrixAt
  ext i j
  have hsym := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.2
  have hpair :=
    tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule A.2
      (basis (bivectorIndex3 j).1) (basis (bivectorIndex3 j).2)
      (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1)
  have hfirst := hsym.1 (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1)
    (basis (bivectorIndex3 j).1) (basis (bivectorIndex3 j).2)
  have hlast := hsym.2.1 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
    (basis (bivectorIndex3 j).1) (basis (bivectorIndex3 j).2)
  have hji : tensor04StandardAt (I := I) (M := M) A.1
      (basis (bivectorIndex3 j).1) (basis (bivectorIndex3 j).2)
      (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) =
    tensor04StandardAt (I := I) (M := M) A.1
      (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
      (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1) := by
    rw [hpair]
    rw [hfirst]
    rw [hlast]
    ring
  simpa [hji]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_trace_eq_sectionalSum
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    Matrix.trace (curvatureOperatorMatrixAt (I := I) x basis A) =
      ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
  unfold Matrix.trace curvatureOperatorMatrixAt
  simp [Matrix.diag]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_eigenvalues_trace_eq_sectionalSum
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ∑ i : Fin 3, (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues i =
      ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
  calc
    ∑ i : Fin 3, (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues i =
        Matrix.trace (curvatureOperatorMatrixAt (I := I) x basis A) := by
      exact (Matrix.IsHermitian.trace_eq_sum_eigenvalues
        (hA := curvatureOperatorMatrixAt_isHermitian (I := I) x basis A)).symm
    _ = ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
      rw [curvatureOperatorMatrixAt_trace_eq_sectionalSum]

noncomputable def orderedSectionalCurvaturesAt
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Fin 3 → Real :=
  (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues₀

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (curvatureOperatorMatrixAt (I := I) x basis A).trace =
      ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
  exact (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).trace_eq_sum_eigenvalues₀

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem orderedSectionalCurvaturesAt_antitone
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    Antitone (orderedSectionalCurvaturesAt (I := I) x basis A) :=
  (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues₀_antitone

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem orderedSectionalCurvaturesAt_two_le_one
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤
      orderedSectionalCurvaturesAt (I := I) x basis A 1 :=
  (orderedSectionalCurvaturesAt_antitone (I := I) x basis A) (by decide : (1 : Fin 3) ≤ 2)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem orderedSectionalCurvaturesAt_one_le_zero
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    orderedSectionalCurvaturesAt (I := I) x basis A 1 ≤
      orderedSectionalCurvaturesAt (I := I) x basis A 0 :=
  (orderedSectionalCurvaturesAt_antitone (I := I) x basis A) (by decide : (0 : Fin 3) ≤ 1)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureOperatorQuadraticEval_eq_matrixQuad
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Fin 3 → Real) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c
        (fun i => basis (bivectorIndex3 i).1) (fun i => basis (bivectorIndex3 i).2) =
      ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
        curvatureOperatorMatrixAt (I := I) x basis A i j := by
  unfold algebraicCurvatureOperatorQuadraticEval curvatureOperatorMatrixAt
  simp

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem bivectorBasisPairing_eq_delta
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) (p q : Fin 3) :
    (g.inner x (basis (bivectorIndex3 p).1) (basis (bivectorIndex3 q).1)) *
        (g.inner x (basis (bivectorIndex3 p).2) (basis (bivectorIndex3 q).2)) -
      (g.inner x (basis (bivectorIndex3 p).1) (basis (bivectorIndex3 q).2)) *
        (g.inner x (basis (bivectorIndex3 p).2) (basis (bivectorIndex3 q).1)) =
      if p = q then (1 : Real) else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [bivectorIndex3, horth 0 0, horth 0 1, horth 0 2, horth 1 0, horth 1 1, horth 1 2,
      horth 2 0, horth 2 1, horth 2 2, delta3]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureIdentityQuadraticEval_bivectorBasis
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) (c : Fin 3 → Real) :
    algebraicCurvatureIdentityQuadraticEval (I := I) g c
        (fun i => basis (bivectorIndex3 i).1)
        (fun i => basis (bivectorIndex3 i).2) =
      ∑ i : Fin 3, c i ^ 2 := by
  unfold algebraicCurvatureIdentityQuadraticEval
  simp [bivectorBasisPairing_eq_delta (I := I) g x basis horth, mul_ite, sq]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureIdentityQuadraticEval_eq_sumSq
    (g : SmoothRiemannianMetric I M) (x : M) {n : Nat}
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    algebraicCurvatureIdentityQuadraticEval (I := I) g c v w =
      (1 / 2 : Real) * ∑ p : Fin 3, ∑ q : Fin 3,
        (∑ i : Fin n, c i *
          (basis.repr (v i) p * basis.repr (w i) q -
            basis.repr (v i) q * basis.repr (w i) p)) ^ 2 := by
  unfold algebraicCurvatureIdentityQuadraticEval
  simp_rw [inner_eq_sum_repr3 (I := I) horth]
  rw [← Fintype.two_mul_sum_mul_gram_sub c (fun i p => basis.repr (v i) p)
    (fun i p => basis.repr (w i) p)]
  ring

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureIdentityQuadraticEval_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) {n : Nat}
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    0 ≤ algebraicCurvatureIdentityQuadraticEval (I := I) g c v w := by
  rw [algebraicCurvatureIdentityQuadraticEval_eq_sumSq (I := I) g x c v w basis horth]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_rayleigh_lower
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Fin 3 → Real) :
    orderedSectionalCurvaturesAt (I := I) x basis A 2 * (∑ i : Fin 3, c i ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
        curvatureOperatorMatrixAt (I := I) x basis A i j := by
  refine (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).mul_sum_sq_le_quad
    (fun i => ?_) c
  exact orderedSectionalCurvaturesAt_antitone (I := I) x basis A
    (show i ≤ (2 : Fin 3) from Fin.le_last _)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
private theorem sum_antisym_pair_eq_bivectorSum {F : Fin 3 → Fin 3 → Real}
    (hanti : ∀ p q : Fin 3, F q p = -F p q) (x y : Fin 3 → Real) :
    ∑ p : Fin 3, ∑ q : Fin 3, x p * y q * F p q =
      ∑ i : Fin 3, (x (bivectorIndex3 i).1 * y (bivectorIndex3 i).2 -
        x (bivectorIndex3 i).2 * y (bivectorIndex3 i).1) * F (bivectorIndex3 i).1 (bivectorIndex3 i).2 := by
  rw [sum_eq_bivectorSum (F := fun i j => x i * y j * F i j)
    (fun i => by rw [show F i i = 0 by linarith [hanti i i], mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hanti (bivectorIndex3 i).1 (bivectorIndex3 i).2, mul_neg, sub_mul, sub_eq_add_neg]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
private theorem tensor04StandardAt_expand_first {x : M}
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (r : Fin 3 → Real) (w z q : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A (∑ p : Fin 3, r p • basis p) w z q =
      ∑ p : Fin 3, r p * tensor04StandardAt (I := I) (M := M) A (basis p) w z q := by
  have hForm := mem_algebraicCurvatureTensorSubmodule.mp hA
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [hForm.add_left, hForm.smul_left]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
private theorem tensor04StandardAt_expand_second {x : M}
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (v : TangentSpace I x) (r : Fin 3 → Real) (z q : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A v (∑ p : Fin 3, r p • basis p) z q =
      ∑ p : Fin 3, r p * tensor04StandardAt (I := I) (M := M) A v (basis p) z q := by
  have hForm := mem_algebraicCurvatureTensorSubmodule.mp hA
  rw [show tensor04StandardAt (I := I) (M := M) A v (∑ p : Fin 3, r p • basis p) z q =
      -tensor04StandardAt (I := I) (M := M) A (∑ p : Fin 3, r p • basis p) v z q from
    hForm.anti_first v (∑ p : Fin 3, r p • basis p) z q]
  rw [tensor04StandardAt_expand_first hA basis r v z q]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show tensor04StandardAt (I := I) (M := M) A v (basis p) z q =
      -tensor04StandardAt (I := I) (M := M) A (basis p) v z q from
    hForm.anti_first v (basis p) z q]
  ring

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
private theorem tensor04StandardAt_expand_pair {x : M}
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (v w z q : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A v w z q =
      ∑ i : Fin 3, (basis.repr v (bivectorIndex3 i).1 * basis.repr w (bivectorIndex3 i).2 -
        basis.repr v (bivectorIndex3 i).2 * basis.repr w (bivectorIndex3 i).1) *
        tensor04StandardAt (I := I) (M := M) A
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2) z q := by
  let T := tensor04StandardAt (I := I) (M := M) A
  have h := mem_algebraicCurvatureTensorSubmodule.mp hA
  rw [← sum_antisym_pair_eq_bivectorSum (F := fun p r => T (basis p) (basis r) z q)
    (fun p r => h.anti_first (basis r) (basis p) z q) (basis.repr v) (basis.repr w)]
  conv_lhs => rw [← basis.sum_repr v, tensor04StandardAt_expand_first hA basis]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [← basis.sum_repr w, tensor04StandardAt_expand_second hA basis]
  simp only [T, Finset.mul_sum, mul_assoc]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {n : Nat} (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ k : Fin n, c k * (basis.repr (v k) (bivectorIndex3 i).1 *
          basis.repr (w k) (bivectorIndex3 i).2 -
          basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1)) *
        (∑ k : Fin n, c k * (basis.repr (v k) (bivectorIndex3 j).1 *
          basis.repr (w k) (bivectorIndex3 j).2 -
          basis.repr (v k) (bivectorIndex3 j).2 * basis.repr (w k) (bivectorIndex3 j).1)) *
        curvatureOperatorMatrixAt (I := I) x basis A i j := by
  let T := tensor04StandardAt (I := I) (M := M) A.1
  have h := mem_algebraicCurvatureTensorSubmodule.mp A.2
  have swap (u v z q) : T u v q z = T z q v u := by
    calc
      T u v q z = T q z u v := h.pair_swap ..
      _ = -T z q u v := h.anti_first ..
      _ = T z q v u := (h.anti_last ..).symm
  let b (k : Fin n) (i : Fin 3) :=
    basis.repr (v k) (bivectorIndex3 i).1 * basis.repr (w k) (bivectorIndex3 i).2 -
    basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1
  refine Eq.trans ?_ (Fintype.sum_mul_sum_bilinear c c b b
    (curvatureOperatorMatrixAt (I := I) x basis A))
  unfold algebraicCurvatureOperatorQuadraticEval
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg (c k * c l * ·) ?_
  rw [tensor04StandardAt_expand_pair A.2 basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold T at swap
  rw [swap, tensor04StandardAt_expand_pair A.2 basis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [swap, ← mul_assoc]
  rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
private theorem sum_antisym_sq_eq_two_bivectorSum {f : Fin 3 → Fin 3 → Real}
    (hanti : ∀ p q : Fin 3, f q p = -f p q) :
    ∑ p : Fin 3, ∑ q : Fin 3, (f p q) ^ 2 =
      2 * ∑ i : Fin 3, (f (bivectorIndex3 i).1 (bivectorIndex3 i).2) ^ 2 := by
  simpa only [sq] using sum_skew_mul_skew (F := f) (G := f)
    (fun i j => hanti j i) (fun i j => hanti j i)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureIdentityQuadraticEval_eq_bivectorNormSq
    (g : SmoothRiemannianMetric I M) (x : M) {n : Nat}
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    algebraicCurvatureIdentityQuadraticEval (I := I) g c v w =
      ∑ i : Fin 3, (∑ k : Fin n, c k * (basis.repr (v k) (bivectorIndex3 i).1 *
        basis.repr (w k) (bivectorIndex3 i).2 -
        basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1)) ^ 2 := by
  rw [algebraicCurvatureIdentityQuadraticEval_eq_sumSq (I := I) g x c v w basis horth]
  have hbridge : (1 / 2 : Real) * ∑ p : Fin 3, ∑ q : Fin 3,
      (∑ k : Fin n, c k * (basis.repr (v k) p * basis.repr (w k) q -
        basis.repr (v k) q * basis.repr (w k) p)) ^ 2 =
    ∑ i : Fin 3, (∑ k : Fin n, c k * (basis.repr (v k) (bivectorIndex3 i).1 *
      basis.repr (w k) (bivectorIndex3 i).2 -
      basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1)) ^ 2 := by
    rw [sum_antisym_sq_eq_two_bivectorSum (f := fun p q => ∑ k : Fin n, c k *
      (basis.repr (v k) p * basis.repr (w k) q - basis.repr (v k) q * basis.repr (w k) p))
      (hanti := fun p q => by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [show basis.repr (v k) q * basis.repr (w k) p -
            basis.repr (v k) p * basis.repr (w k) q =
            -(basis.repr (v k) p * basis.repr (w k) q -
              basis.repr (v k) q * basis.repr (w k) p) by
          ring]
        ring)]
    simp [bivectorIndex3]
  rw [hbridge]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureOperatorQuadraticEval_rayleighLower
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {n : Nat} (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    orderedSectionalCurvaturesAt (I := I) x basis A 2 *
        algebraicCurvatureIdentityQuadraticEval (I := I) g c v w ≤
      algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w := by
  rw [algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad (I := I) x basis A c v w]
  rw [algebraicCurvatureIdentityQuadraticEval_eq_bivectorNormSq (I := I) g x c v w basis horth]
  exact curvatureOperatorMatrixAt_rayleigh_lower (I := I) x basis A
    (fun i => ∑ k : Fin n, c k * (basis.repr (v k) (bivectorIndex3 i).1 *
      basis.repr (w k) (bivectorIndex3 i).2 -
      basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1))

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixAt_quad_eq_inner
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Fin 3 → Real) :
    ∑ i : Fin 3, ∑ j : Fin 3, c i * c j * curvatureOperatorMatrixAt (I := I) x basis A i j =
      inner Real
        ((curvatureOperatorMatrixAt (I := I) x basis A).toEuclideanLin
          ((EuclideanSpace.equiv (Fin 3) Real).symm c))
        ((EuclideanSpace.equiv (Fin 3) Real).symm c) := by
  exact Matrix.real_quad_eq_inner _ _

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem exists_orderedSectionalCurvaturesAt_rayleigh
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (i : Fin 3) :
    ∃ c : Fin 3 → Real,
      algebraicCurvatureIdentityQuadraticEval (I := I) g c
          (fun i => basis (bivectorIndex3 i).1)
          (fun i => basis (bivectorIndex3 i).2) = 1 ∧
        algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c
          (fun i => basis (bivectorIndex3 i).1)
          (fun i => basis (bivectorIndex3 i).2) =
            orderedSectionalCurvaturesAt (I := I) x basis A i := by
  obtain ⟨c, hc, hq⟩ :=
    (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).exists_sum_sq_eq_one_quad_eq i
  exact ⟨c, (algebraicCurvatureIdentityQuadraticEval_bivectorBasis
    (I := I) g x basis horth c).trans hc,
    (algebraicCurvatureOperatorQuadraticEval_eq_matrixQuad (I := I) x basis A c).trans hq⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x} {K : Real} :
    curvatureOperatorLowerBoundAt (I := I) g x A K ↔
      -orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤ K := by
  constructor
  · intro hK
    obtain ⟨c, hc, hq⟩ := exists_orderedSectionalCurvaturesAt_rayleigh
      (I := I) g x basis horth A 2
    have hb := hK 3 c (fun i => basis (bivectorIndex3 i).1) (fun i => basis (bivectorIndex3 i).2)
    rw [hc, hq, mul_one] at hb
    exact neg_le_iff_add_nonneg'.mpr hb
  · intro hK n c v w
    have hray := algebraicCurvatureOperatorQuadraticEval_rayleighLower
      (I := I) g x basis horth A c v w
    have hid : 0 ≤ algebraicCurvatureIdentityQuadraticEval (I := I) g c v w :=
      algebraicCurvatureIdentityQuadraticEval_nonneg (I := I) g x c v w basis horth
    have hsum : 0 ≤ orderedSectionalCurvaturesAt (I := I) x basis A 2 + K := by linarith
    have hmain : 0 ≤ (orderedSectionalCurvaturesAt (I := I) x basis A 2 + K) *
        algebraicCurvatureIdentityQuadraticEval (I := I) g c v w :=
      mul_nonneg hsum hid
    nlinarith [hray, hmain]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem leastCurvatureOperatorEigenvalueAt_eq_sectionalMin
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    leastCurvatureOperatorEigenvalueAt (I := I) g x A =
      orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
  dsimp [leastCurvatureOperatorEigenvalueAt]
  have hext : {K : Real | curvatureOperatorLowerBoundAt (I := I) g x A K} =
      Set.Ici (-orderedSectionalCurvaturesAt (I := I) x basis A 2) := by
    ext K
    rw [Set.mem_ofPred, Set.mem_Ici]
    exact curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I) g basis horth
  rw [hext, csInf_Ici]
  ring

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    {g : SmoothRiemannianMetric I M} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x} {K : Real} :
    curvatureOperatorLowerBoundAt (I := I) g x A K ↔
      -leastCurvatureOperatorEigenvalueAt (I := I) g x A ≤ K := by
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis horth A]
  exact curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
    (I := I) g basis horth

omit [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    (g : SmoothRiemannianMetric I M) {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x} :
    0 ≤ leastCurvatureOperatorEigenvalueAt (I := I) g x A ↔
      A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x hdim
  constructor
  · intro hleast
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have hlower : curvatureOperatorLowerBoundAt (I := I) g x A 0 :=
      (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
        (I := I) basis horth).mpr (by linarith)
    simpa [curvatureOperatorLowerBoundAt] using hlower n c v w
  · intro hcone
    have hlower : curvatureOperatorLowerBoundAt (I := I) g x A 0 := by
      intro n c v w
      simpa using
        (mem_algebraicCurvatureOperatorNonnegativeCone.mp hcone n c v w)
    have hleast :=
      (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
        (I := I) basis horth).mp hlower
    linarith

omit [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem leastCurvatureOperatorEigenvalueAt_scaleMetric_smul
    (a : Real) (ha : 0 < a) (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    leastCurvatureOperatorEigenvalueAt (I := I) (scaleMetric (I := I) a ha g) x (a • A) =
      a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  obtain ⟨basis, horth⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_orthonormalBasisAt (I := I) g x hdim
  obtain ⟨basisScaled, horthScaled⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_orthonormalBasisAt
      (I := I) (scaleMetric (I := I) a ha g) x hdim
  have hbase : curvatureOperatorLowerBoundAt (I := I) g x A
      (-leastCurvatureOperatorEigenvalueAt (I := I) g x A) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      (I := I) basis horth).2 le_rfl
  have hscaleFactor :
      a * (-(a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x A)) =
        -leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
    field_simp [ne_of_gt ha]
  have hscaled : curvatureOperatorLowerBoundAt (I := I)
      (scaleMetric (I := I) a ha g) x (a • A)
      (-(a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x A)) := by
    rw [curvatureOperatorLowerBoundAt_scaleMetric]
    rw [hscaleFactor]
    exact hbase
  have hlower :
      -leastCurvatureOperatorEigenvalueAt (I := I)
          (scaleMetric (I := I) a ha g) x (a • A) ≤
        -(a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x A) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      (I := I) basisScaled horthScaled).1 hscaled
  have hscaledBase : curvatureOperatorLowerBoundAt (I := I)
      (scaleMetric (I := I) a ha g) x (a • A)
      (-leastCurvatureOperatorEigenvalueAt (I := I)
        (scaleMetric (I := I) a ha g) x (a • A)) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      (I := I) basisScaled horthScaled).2 le_rfl
  have horiginal : curvatureOperatorLowerBoundAt (I := I) g x A
      (a * (-leastCurvatureOperatorEigenvalueAt (I := I)
        (scaleMetric (I := I) a ha g) x (a • A))) :=
    (curvatureOperatorLowerBoundAt_scaleMetric (I := I) ha).1 hscaledBase
  have hupper : -leastCurvatureOperatorEigenvalueAt (I := I) g x A ≤
      a * (-leastCurvatureOperatorEigenvalueAt (I := I)
        (scaleMetric (I := I) a ha g) x (a • A)) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      (I := I) basis horth).1 horiginal
  apply le_antisymm
  · have hmul : a * leastCurvatureOperatorEigenvalueAt (I := I)
        (scaleMetric (I := I) a ha g) x (a • A) ≤
      leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
      linarith
    have hmulInv := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr ha))
    calc
      leastCurvatureOperatorEigenvalueAt (I := I)
          (scaleMetric (I := I) a ha g) x (a • A) =
          a⁻¹ * (a * leastCurvatureOperatorEigenvalueAt (I := I)
            (scaleMetric (I := I) a ha g) x (a • A)) := by
            field_simp [ne_of_gt ha]
      _ ≤ a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x A := hmulInv
  · linarith

omit [SigmaCompactSpace M] in
theorem leastCurvatureOperatorEigenvalueAt_scaleMetric
    [IsManifold I 3 M]
    (a : Real) (ha : 0 < a) (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3) :
    leastCurvatureOperatorEigenvalueAt (I := I) (scaleMetric (I := I) a ha g) x
        (metricAlgebraicCurvatureTensorAt (I := I) (M := M)
          (scaleMetric (I := I) a ha g) x) =
      a⁻¹ * leastCurvatureOperatorEigenvalueAt (I := I) g x
        (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x) := by
  rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
  exact leastCurvatureOperatorEigenvalueAt_scaleMetric_smul
    (I := I) a ha g x hdim (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem leastCurvatureOperatorEigenvalueAt_mul_identity_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {n : Nat} (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    leastCurvatureOperatorEigenvalueAt (I := I) g x A *
        algebraicCurvatureIdentityQuadraticEval (I := I) g c v w ≤
      algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w := by
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis horth A]
  exact algebraicCurvatureOperatorQuadraticEval_rayleighLower
    (I := I) g x basis horth A c v w

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem exists_leastCurvatureOperatorEigenvalueAt_rayleigh_minimizer
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ∃ c : Fin 3 → Real,
      algebraicCurvatureIdentityQuadraticEval (I := I) g c
          (fun i => basis (bivectorIndex3 i).1)
          (fun i => basis (bivectorIndex3 i).2) = 1 ∧
        algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c
          (fun i => basis (bivectorIndex3 i).1)
          (fun i => basis (bivectorIndex3 i).2) =
            leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis horth A]
  exact exists_orderedSectionalCurvaturesAt_rayleigh (I := I) g x basis horth A 2

omit [SigmaCompactSpace M] in
theorem exists_pos_curvatureOperatorLowerBound
    [IsManifold I 3 M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank Real E = 3) :
    ∃ K : Real, 0 < K ∧ ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) g x
        (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x) K := by
  obtain ⟨C, _, hRm⟩ := exists_rm04_bound (I := I) (M := M) g
  refine ⟨9 * Real.sqrt C + 1, by positivity, fun x => ?_⟩
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x
    (by change Module.finrank Real E = 3; exact hdim)
  apply (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    (I := I) basis horth).2
  let A := metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x
  obtain ⟨c, hidentity, hoperator⟩ :=
    exists_leastCurvatureOperatorEigenvalueAt_rayleigh_minimizer
      (I := I) g x basis horth A
  let v : Fin 3 → TangentSpace I x := fun i => basis (bivectorIndex3 i).1
  let w : Fin 3 → TangentSpace I x := fun i => basis (bivectorIndex3 i).2
  have hidentity' : algebraicCurvatureIdentityQuadraticEval (I := I) g c v w = 1 := by
    simpa [v, w] using hidentity
  have hoperator' : algebraicCurvatureOperatorQuadraticEval (I := I) A c v w =
      leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
    simpa [v, w] using hoperator
  have hnormsum : ∑ i : Fin 3, c i ^ 2 = 1 := by
    rw [algebraicCurvatureIdentityQuadraticEval_bivectorBasis
      (I := I) g x basis horth c] at hidentity
    exact hidentity
  have hc : ∀ i : Fin 3, |c i| ≤ 1 := by
    intro i
    rw [← sq_le_one_iff_abs_le_one]
    rw [← hnormsum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have hON : ∀ i j : Fin 3,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    simpa [OrthonormalBasisAt, delta3] using horth
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    change MetricInverseInBasis (I := I) g x basis
      (fun a k : Fin 3 => if a = k then 1 else 0)
    exact metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hcomponent : ∀ i j : Fin 3,
      |metricRm04StandardAt (I := I) (M := M) g x (v i) (w i) (w j) (v j)| ≤
        Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) := by
    intro i j
    have hcomp := abs_component0S_le_sqrt_normSq0S (I := I) g basis hinv
      (metricRm04At (I := I) (M := M) g x)
      (slots4 (bivectorIndex3 i).1 (bivectorIndex3 i).2
        (bivectorIndex3 j).2 (bivectorIndex3 j).1)
    change |rm04CompAt (I := I) basis (metricRm04At (I := I) (M := M) g x)
      (bivectorIndex3 i).1 (bivectorIndex3 i).2
      (bivectorIndex3 j).2 (bivectorIndex3 j).1| ≤ _ at hcomp
    rw [rm04CompAt_apply] at hcomp
    simpa [v, w, metricRm04StandardAt_apply] using hcomp
  have heval :
      |algebraicCurvatureOperatorQuadraticEval (I := I) A c v w| ≤
        9 * Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) := by
    unfold algebraicCurvatureOperatorQuadraticEval
    calc
      |∑ i : Fin 3, ∑ j : Fin 3,
          c i * c j * tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
            (v i) (w i) (w j) (v j)| ≤
          ∑ i : Fin 3, ∑ j : Fin 3,
            |c i * c j * tensor04StandardAt (I := I) (M := M)
              (A : Tensor04At (I := I) (M := M) x) (v i) (w i) (w j) (v j)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro i _
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          Real.sqrt (normSq0S (I := I) g x 4
            (metricRm04At (I := I) (M := M) g x)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul]
        have hcoef : |c i| * |c j| ≤ 1 := by
          calc
            |c i| * |c j| ≤ 1 * 1 :=
              mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hcomp :
            |tensor04StandardAt (I := I) (M := M)
              (A : Tensor04At (I := I) (M := M) x) (v i) (w i) (w j) (v j)| ≤
              Real.sqrt (normSq0S (I := I) g x 4
                (metricRm04At (I := I) (M := M) g x)) := by
          simpa [A, metricAlgebraicCurvatureTensorAt_coe] using hcomponent i j
        simpa only [one_mul] using
          (mul_le_mul hcoef hcomp (abs_nonneg _) zero_le_one)
      _ = 9 * Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) := by
        simp only [Fin.sum_univ_three]
        ring
  rw [hoperator'] at heval
  have hsqrt : Real.sqrt (normSq0S (I := I) g x 4
      (metricRm04At (I := I) (M := M) g x)) ≤ Real.sqrt C := by
    apply Real.sqrt_le_sqrt
    simpa using hRm x
  have habs : |leastCurvatureOperatorEigenvalueAt (I := I) g x A| ≤
      9 * Real.sqrt C :=
    heval.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  have hneg : -leastCurvatureOperatorEigenvalueAt (I := I) g x A ≤
      9 * Real.sqrt C := (neg_le_abs _).trans habs
  simpa [A] using hneg.trans (le_add_of_nonneg_right zero_le_one)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
  [SigmaCompactSpace M] [T2Space M] in
theorem orderedSectionalCurvaturesAt_two_basis_independent
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis₁ basis₂ : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth₁ : OrthonormalBasisAt (I := I) g x basis₁)
    (horth₂ : OrthonormalBasisAt (I := I) g x basis₂)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    orderedSectionalCurvaturesAt (I := I) x basis₁ A 2 =
      orderedSectionalCurvaturesAt (I := I) x basis₂ A 2 := by
  rw [← leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis₁ horth₁ A,
    ← leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis₂ horth₂ A]

end DifferentialGeometry.Geometry.Curvature.DimensionThree
