/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Matrix.Symmetric
import ReasLib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Frobenius geometry on real symmetric matrices

The norm and inner product induced by the identity form on real square matrices
restrict to their real symmetric submodule.
-/

public section

open Matrix
open scoped BigOperators

noncomputable section

namespace Matrix

/-- The identity form gives real square matrices their Frobenius normed additive group,
with norm `X ↦ Real.sqrt (Matrix.trace (X * Xᵀ))`. -/
@[expose, instance_reducible] def identityFrobeniusNormedAddCommGroup {n : ℕ} :
    NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
  toMatrixNormedAddCommGroup (1 : Matrix (Fin n) (Fin n) ℝ) PosDef.one

/-- The real inner product induced by the identity form on square matrices with the Frobenius
norm is the trace pairing `(X, Y) ↦ Matrix.trace (Y * Xᵀ)`. -/
@[expose, instance_reducible] def identityFrobeniusInnerProductSpace {n : ℕ} :
    @InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (identityFrobeniusNormedAddCommGroup (n := n)).toSeminormedAddCommGroup :=
  toMatrixInnerProductSpace (1 : Matrix (Fin n) (Fin n) ℝ) PosDef.one.posSemidef

end Matrix

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The real symmetric submodule inherits the identity-induced Frobenius normed group. -/
@[expose] instance symmetricMatrixNormedAddCommGroup :
    NormedAddCommGroup (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  @Submodule.normedAddCommGroup ℝ _ _ Matrix.identityFrobeniusNormedAddCommGroup _
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The Frobenius metric on the real symmetric submodule is the metric of its normed group. -/
@[expose] instance (priority := 1100) symmetricMatrixMetricSpace :
    MetricSpace (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  symmetricMatrixNormedAddCommGroup.toMetricSpace

/-- The Frobenius pseudometric on real symmetric matrices is induced by their normed group. -/
@[expose] instance (priority := 1100) symmetricMatrixPseudoMetricSpace :
    PseudoMetricSpace (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  symmetricMatrixNormedAddCommGroup.toPseudoMetricSpace

/-- The uniformity on real symmetric matrices is induced by the Frobenius metric. -/
@[expose] instance (priority := 1100) symmetricMatrixUniformSpace :
    UniformSpace (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  symmetricMatrixNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace

/-- The topology on real symmetric matrices is induced by the Frobenius metric. -/
@[expose] instance (priority := 1100) symmetricMatrixTopologicalSpace :
    TopologicalSpace (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  symmetricMatrixNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The real symmetric submodule is a real normed space for the inherited Frobenius norm. -/
@[expose] instance symmetricMatrixNormedSpace :
    NormedSpace ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  @Submodule.normedSpace ℝ ℝ _ _ _ _
    (Matrix.identityFrobeniusNormedAddCommGroup (n := n)).toSeminormedAddCommGroup
    (Matrix.identityFrobeniusInnerProductSpace (n := n)).toNormedSpace _ _
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The real symmetric submodule inherits the identity-induced Frobenius inner product. -/
@[expose] instance symmetricMatrixInnerProductSpace :
    InnerProductSpace ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  @Submodule.innerProductSpace ℝ _ _
    (Matrix.identityFrobeniusNormedAddCommGroup (n := n)).toSeminormedAddCommGroup
    Matrix.identityFrobeniusInnerProductSpace
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The Frobenius pairing of two real symmetric matrices is their inherited real inner product. -/
abbrev frobeniusInner
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  inner ℝ X Y

scoped[RealSymmetricMatrixSpace] notation "⟪" X ", " Y "⟫_F" =>
  RealSymmetricMatrixSpace.frobeniusInner X Y

/-- The Frobenius pairing of real symmetric matrices `X` and `Y` equals the trace of `Xᵀ * Y`. -/
theorem frobeniusInner_def
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪X, Y⟫_F = Matrix.trace (X.valᵀ * Y.val) := by
  change Matrix.trace (Y.val * 1 * X.valᴴ) = Matrix.trace (X.valᵀ * Y.val)
  simpa only [mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.trace_mul_comm Y.val X.valᵀ

/-- The Frobenius pairing of real symmetric matrices X and Y is the trace of Y * X. -/
theorem frobeniusInner_eq_trace_mul
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪X, Y⟫_F = Matrix.trace (Y.val * X.val) := by
  rw [frobeniusInner_def, (mem_iff_isSymm.mp X.property).eq]
  exact Matrix.trace_mul_comm _ _

/-- The Frobenius pairing of the symmetric identity with a real symmetric matrix is its trace. -/
theorem frobeniusInner_identity_eq_trace
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪identity, X⟫_F = Matrix.trace X.val := by
  rw [frobeniusInner_def, coe_identity, Matrix.transpose_one, one_mul]

/-- The trace of the `k`-th power of a real symmetric matrix is the Frobenius pairing
of the symmetric identity matrix with that power. -/
theorem powerTrace_eq_frobeniusInner_one (k : ℕ)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    π[k] X = ⟪identity, X ^ k⟫_F :=
  (frobeniusInner_identity_eq_trace (X ^ k)).symm

/-- The Frobenius pairing of a real symmetric matrix `X` with the symmetric square
`sandwich Y identity` of `Y` equals the trace of `(Y * X) * Y`. -/
theorem frobeniusInner_square_eq_trace_sandwich
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪X, sandwich Y identity⟫_F = Matrix.trace (Y.val * X.val * Y.val) := by
  have hX := mem_iff_isSymm.mp X.property
  rw [frobeniusInner_def, hX.eq]
  change Matrix.trace (X.val * (sandwich Y identity : Matrix (Fin n) (Fin n) ℝ)) = _
  rw [coe_sandwich, coe_identity, mul_one, ← Matrix.mul_assoc]
  exact Matrix.trace_mul_cycle X.val Y.val Y.val

/-- The Frobenius pairing of the symmetric identity with the symmetric sandwich
`sandwich Y X` equals the trace of `(Y * X) * Y`. -/
theorem frobeniusInner_one_sandwich_eq_trace
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪identity, sandwich Y X⟫_F = Matrix.trace (Y.val * X.val * Y.val) := by
  simpa only [coe_sandwich] using frobeniusInner_identity_eq_trace (sandwich Y X)

/-- For real symmetric matrices `X` and `Y`, the trace of `(Y * X) * Y` equals both the
Frobenius pairing of `X` with the symmetric square of `Y` and the pairing of the symmetric
identity with `sandwich Y X`. -/
theorem frobeniusInner_square_trace_sandwich
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪X, sandwich Y identity⟫_F = Matrix.trace (Y.val * X.val * Y.val) ∧
      Matrix.trace (Y.val * X.val * Y.val) = ⟪identity, sandwich Y X⟫_F :=
  ⟨frobeniusInner_square_eq_trace_sandwich X Y, (frobeniusInner_one_sandwich_eq_trace X Y).symm⟩

/-- The Frobenius pairing of real symmetric matrices is the double sum of the
products of their corresponding entries. -/
theorem frobeniusInner_eq_sum_entrywise_mul
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪X, Y⟫_F = ∑ i : Fin n, ∑ j : Fin n, X.val i j * Y.val i j := by
  rw [frobeniusInner_def]
  exact _root_.trace_transpose_mul_eq_sum_entrywise_mul X.val Y.val

/-- The real symmetric submodule is a uniform additive group for the inherited uniformity. -/
instance symmetricMatrixIsUniformAddGroup :
    IsUniformAddGroup (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- The norm of a real symmetric matrix in the submodule equals its ambient Frobenius norm. -/
@[simp] theorem norm_coe
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ‖X‖ = @norm _ (Matrix.identityFrobeniusNormedAddCommGroup (n := n)).toNorm X.val :=
  @Submodule.coe_norm ℝ _ _
    (Matrix.identityFrobeniusNormedAddCommGroup (n := n)).toSeminormedAddCommGroup _ _ X

/-- The induced real inner product on symmetric matrices is the Frobenius pairing. -/
@[simp] theorem inner_eq_frobeniusInner
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    inner ℝ X Y = ⟪X, Y⟫_F :=
  rfl

/-- The Frobenius norm of a real symmetric matrix is the square root of its Frobenius
self-pairing. -/
theorem norm_eq_sqrt_frobeniusInner
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ‖X‖ = Real.sqrt (⟪X, X⟫_F) := by
  change ‖X‖ = Real.sqrt (inner ℝ X X)
  exact norm_eq_sqrt_real_inner X

/-- The Frobenius self-pairing of a real symmetric matrix is nonnegative. -/
theorem frobeniusInner_self_nonneg
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ ⟪X, X⟫_F := by
  change 0 ≤ inner ℝ X X
  exact real_inner_self_nonneg

/-- The finite-dimensional real symmetric submodule is complete in the inherited uniformity. -/
instance symmetricMatrixCompleteSpace :
    CompleteSpace (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  FiniteDimensional.complete ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The squared Frobenius norm of a real symmetric matrix is the sum of the squares
of its eigenvalues, counted with multiplicity. -/
theorem norm_sq_eq_sum_eigenvalues_sq
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ‖X‖ ^ (2 : ℕ) =
      ∑ i : Fin n, ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i) ^ (2 : ℕ) := by
  have hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  calc
    ‖X‖ ^ (2 : ℕ) = frobeniusInner X X := (real_inner_self_eq_norm_sq X).symm
    _ = Matrix.trace (X.val * X.val) := frobeniusInner_eq_trace_mul X X
    _ = ∑ i : Fin n, (hX.eigenvalues i) ^ (2 : ℕ) := by
      simpa only [pow_two, RCLike.ofReal_real_eq_id, id_eq] using
        hX.trace_pow_eq_sum_eigenvalue_pow 2

/-- A positive-semidefinite symmetric matrix has Frobenius norm bounded by
its trace. -/
theorem norm_le_trace_of_posSemidef
    {P : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hP : P.val.PosSemidef) :
    ‖P‖ ≤ Matrix.trace P.val := by
  have hHermitian := (mem_iff_isSymm.mp P.property).isHermitian_of_real
  have hnonneg (i : Fin n) : 0 ≤ hHermitian.eigenvalues i := hP.eigenvalues_nonneg i
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, hHermitian.eigenvalues i := by
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i
  have hsum_sq_le :
      ∑ i : Fin n, (hHermitian.eigenvalues i) ^ (2 : ℕ) ≤
        (∑ i : Fin n, hHermitian.eigenvalues i) ^ (2 : ℕ) := by
    -- Every nonnegative eigenvalue is bounded by the total trace budget, so the `ℓ₂` square is
    -- controlled by the square of the `ℓ₁` sum.
    calc
      ∑ i : Fin n, (hHermitian.eigenvalues i) ^ (2 : ℕ) =
          ∑ i : Fin n, hHermitian.eigenvalues i * hHermitian.eigenvalues i := by
            simp [pow_two]
      _ ≤ ∑ i : Fin n, hHermitian.eigenvalues i * ∑ j : Fin n, hHermitian.eigenvalues j := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i))
              (hnonneg i)
      _ = (∑ i : Fin n, hHermitian.eigenvalues i) ^ (2 : ℕ) := by
            simp [pow_two, Finset.sum_mul]
  have htrace_eq :
      Matrix.trace P.val = ∑ i : Fin n, hHermitian.eigenvalues i := by
    simpa using hHermitian.trace_eq_sum_eigenvalues
  have hnorm_sq :
      ‖P‖ ^ (2 : ℕ) ≤ (Matrix.trace P.val) ^ (2 : ℕ) := by
    rw [norm_sq_eq_sum_eigenvalues_sq (n := n) P, htrace_eq]
    exact hsum_sq_le
  have htrace_nonneg : 0 ≤ Matrix.trace P.val := hP.trace_nonneg
  -- Taking square roots is safe because both sides are nonnegative.
  nlinarith [hnorm_sq, norm_nonneg P, htrace_nonneg]

end RealSymmetricMatrixSpace
