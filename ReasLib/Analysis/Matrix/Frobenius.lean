module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius inner product on matrices

The canonical Frobenius inner product on real finite-index matrices, together with the laws
identifying it with the trace pairing `Matrix.trace (Aᵀ * B)` and with the entrywise double sum.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

variable {m n : ℕ}

universe u v

namespace Matrix

/-- View a real matrix in the nested `ℓ²` model, grouping entries by row. -/
@[expose] public def frobeniusToLp {ι : Type u} {κ : Type v} (A : Matrix ι κ ℝ) :
    WithLp 2 (ι → WithLp 2 (κ → ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

/-- The Frobenius pairing on finite real matrices is the inner product of their images
in the nested finite-product `ℓ²` model. -/
@[expose, instance_reducible] public def frobeniusInner
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] : Inner ℝ (Matrix ι κ ℝ) where
  inner A B := inner ℝ (frobeniusToLp A) (frobeniusToLp B)

/-- Finite real matrices with the Frobenius norm and pairing form a real inner product space. -/
@[expose, instance_reducible] public def frobeniusInnerProductSpace
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    InnerProductSpace ℝ (Matrix ι κ ℝ) := by
  refine
    { toInner := frobeniusInner
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro A
    -- Transport the Frobenius norm and pairing to the nested `PiLp 2` model.
    change ‖frobeniusToLp A‖ ^ 2 = RCLike.re (inner ℝ (frobeniusToLp A) (frobeniusToLp A))
    exact norm_sq_eq_re_inner (frobeniusToLp A)
  · intro A B
    -- The transported pairing inherits conjugate symmetry from the nested inner product.
    change star (inner ℝ (frobeniusToLp B) (frobeniusToLp A)) =
        inner ℝ (frobeniusToLp A) (frobeniusToLp B)
    exact inner_conj_symm (frobeniusToLp A) (frobeniusToLp B)
  · intro A B C
    -- The rowwise transport preserves addition.
    simpa [frobeniusToLp] using!
      inner_add_left (frobeniusToLp A) (frobeniusToLp B) (frobeniusToLp C)
  · intro A B r
    -- The rowwise transport preserves scalar multiplication.
    simpa [frobeniusToLp] using!
      inner_smul_left (frobeniusToLp A) (frobeniusToLp B) r

namespace Norms.Frobenius

attribute [scoped instance] Matrix.frobeniusInner
attribute [scoped instance] Matrix.frobeniusInnerProductSpace

end Norms.Frobenius

end Matrix

/-- The Frobenius pairing on real matrices is the trace formula `Tr(Aᵀ B)`, equivalently the sum
of the entrywise products. -/
public theorem trace_transpose_mul_eq_sum_entrywise_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  rw [show Matrix.trace (Aᵀ * B) = ∑ j, ∑ i, A i j * B i j by
    simp [Matrix.trace, Matrix.mul_apply]]
  rw [Finset.sum_comm]

/-- The Frobenius norm of a real matrix is the square root of the trace of its transpose
multiplied by itself. -/
public theorem frobenius_norm_eq_sqrt_trace_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = √(Matrix.trace (Aᵀ * A)) := by
  rw [Matrix.frobenius_norm_def, trace_transpose_mul_eq_sum_entrywise_mul, Real.sqrt_eq_rpow]
  congr 1
  simp [pow_two]

/-- The trace `Matrix.trace (Aᵀ * A)` is the sum of the squares of the entries of `A`. -/
public theorem trace_transpose_mul_eq_sum_sq_entries (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simpa [pow_two] using
    (trace_transpose_mul_eq_sum_entrywise_mul (A := A) (B := A))

namespace Matrix

/-- The Frobenius inner product of two finite real matrices is the sum of their entrywise
products. -/
public theorem frobenius_inner_eq_sum_mul
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    inner ℝ A B = ∑ i, ∑ j, A i j * B i j := by
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, A i j * B i j
  rw [PiLp.inner_apply]
  have hrow (i : m) :
      inner ℝ (WithLp.toLp 2 fun j ↦ A i j) (WithLp.toLp 2 fun j ↦ B i j) =
        ∑ j, A i j * B i j := by
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

/-- The Frobenius norm of a finite real matrix is the square root of the sum of the
squares of its entries. -/
public theorem frobenius_norm_eq_sqrt_sum_sq
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, (A i j) ^ (2 : ℕ)) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two,
    Real.norm_eq_abs, sq_abs]

/-- Squaring the Frobenius norm of a finite real matrix gives the sum of the
squares of all its entries. -/
public theorem frobenius_norm_sq_eq_sum_sq
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ (2 : ℕ) = ∑ i, ∑ j, A i j ^ (2 : ℕ) := by
  have hnorm :
      ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) := by
    simpa [Real.sqrt_eq_rpow] using (Matrix.frobenius_norm_def A)
  calc
    ‖A‖ ^ (2 : ℕ) = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) ^ (2 : ℕ) := by
      rw [hnorm]
    _ = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := by
      apply Real.sq_sqrt
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    _ = ∑ i, ∑ j, A i j ^ (2 : ℕ) := by
      simp_rw [Real.norm_eq_abs, sq_abs]

/-- The Frobenius inner product on real matrices is the trace pairing `Tr(Bᵀ A)`. -/
public theorem inner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ A B = Matrix.trace (Bᵀ * A) := by
  rw [trace_transpose_mul_eq_sum_entrywise_mul]
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, B i j * A i j
  rw [PiLp.inner_apply]
  have hrow :
      ∀ i,
        inner ℝ (WithLp.toLp 2 fun j ↦ A i j) (WithLp.toLp 2 fun j ↦ B i j) =
          ∑ j, B i j * A i j := by
    intro i
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

/-- The inner product of two real rectangular matrices in the nested `ℓ²` model is the trace
of the transpose of the first matrix multiplied by the second. -/
public theorem frobeniusToLp_inner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ (frobeniusToLp A) (frobeniusToLp B) = Matrix.trace (Aᵀ * B) := by
  have h := inner_eq_trace_transpose_mul B A
  change inner ℝ (frobeniusToLp B) (frobeniusToLp A) = Matrix.trace (Aᵀ * B) at h
  exact (real_inner_comm (frobeniusToLp B) (frobeniusToLp A)).trans h

/-- The Frobenius norm of a real rectangular matrix is the square root of the sum of the
squared norms of its entries. -/
public theorem frobenius_norm_eq_sqrt_sum_mul_norm (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ * ‖A i j‖) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two, pow_two]

universe w

/-- Left multiplication by a bundled unitary matrix preserves the Frobenius norm
of a finite rectangular matrix over an `RCLike` field. -/
public theorem frobenius_norm_mul_eq_of_unitary
    {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜) :
    ‖(U : Matrix n n 𝕜) * A‖ = ‖A‖ := by
  have hsum :
      ∑ i, ∑ j, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ) =
        ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by
    calc
      ∑ i : n, ∑ j : m, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ)
          = ∑ j : m, ∑ i : n, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ) := by
              exact
                (Finset.sum_comm :
                  (∑ i : n, ∑ j : m, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ)) =
                    ∑ j : m, ∑ i : n, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ))
      _ = ∑ j : m, ∑ i : n, ‖A i j‖ ^ (2 : ℝ) := by
            apply Finset.sum_congr rfl
            intro j _
            have hUnitary :
                ((Matrix.toEuclideanCLM :
                    Matrix n n 𝕜 ≃⋆ₐ[𝕜]
                      (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n))
                  (U : Matrix n n 𝕜)) ∈
                  unitary (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) := by
              exact Unitary.map_mem
                (Matrix.toEuclideanCLM :
                  Matrix n n 𝕜 ≃⋆ₐ[𝕜]
                    (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n))
                U.2
            have hmul_col :
                (U : Matrix n n 𝕜) *ᵥ A.col j = ((U : Matrix n n 𝕜) * A).col j := by
              ext i
              simp [Matrix.mulVec, Matrix.col_apply, Matrix.mul_apply, dotProduct]
            have hcol :
                ‖WithLp.toLp 2 (((U : Matrix n n 𝕜) * A).col j)‖ = ‖WithLp.toLp 2 (A.col j)‖ := by
              simpa only [Matrix.toEuclideanCLM_toLp, hmul_col] using
                ContinuousLinearMap.norm_map_of_mem_unitary hUnitary (WithLp.toLp 2 (A.col j))
            have hsq : ‖WithLp.toLp 2 (((U : Matrix n n 𝕜) * A).col j)‖ ^ 2 = ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
              exact congrArg (fun x : ℝ ↦ x ^ (2 : ℕ)) hcol
            simpa only [PiLp.norm_sq_eq_of_L2, Matrix.col_apply, Real.rpow_two] using hsq
      _ = ∑ i : n, ∑ j : m, ‖A i j‖ ^ (2 : ℝ) := by
            exact
              (Finset.sum_comm : (∑ j : m, ∑ i : n, ‖A i j‖ ^ (2 : ℝ)) =
                ∑ i : n, ∑ j : m, ‖A i j‖ ^ (2 : ℝ))
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, hsum]

/-- If `U` belongs to the unitary group, then left multiplication by `U` preserves
the Frobenius norm of a finite rectangular matrix over an `RCLike` field. -/
public theorem frobenius_norm_mul_eq_of_mem_unitary
    {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜) :
    ‖U * A‖ = ‖A‖ := by
  exact frobenius_norm_mul_eq_of_unitary ⟨U, hU⟩ A

end Matrix
