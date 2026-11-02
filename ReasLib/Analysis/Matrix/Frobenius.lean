module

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

namespace Matrix

/-- The nested `ℓ²` model used to transport the Frobenius inner product onto
`Matrix (Fin m) (Fin n) ℝ`. -/
@[expose] public def frobeniusToLp (A : Matrix (Fin m) (Fin n) ℝ) :
    WithLp 2 (Fin m → WithLp 2 (Fin n → ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

/-- The real matrix space `ℝ^(m × n)` carries the canonical Frobenius inner product. -/
@[expose, instance_reducible] public def frobeniusInnerProductSpace :
    InnerProductSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := by
  refine
    { inner := fun A B ↦ inner ℝ (frobeniusToLp A) (frobeniusToLp B)
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro A
    change ‖frobeniusToLp A‖ ^ 2 = RCLike.re (inner ℝ (frobeniusToLp A) (frobeniusToLp A))
    exact norm_sq_eq_re_inner (frobeniusToLp A)
  · intro A B
    change star (inner ℝ (frobeniusToLp B) (frobeniusToLp A)) =
        inner ℝ (frobeniusToLp A) (frobeniusToLp B)
    exact inner_conj_symm (frobeniusToLp A) (frobeniusToLp B)
  · intro A B C
    simpa [frobeniusToLp] using!
      inner_add_left (frobeniusToLp A) (frobeniusToLp B) (frobeniusToLp C)
  · intro A B r
    simpa [frobeniusToLp] using!
      inner_smul_left (frobeniusToLp A) (frobeniusToLp B) r

namespace Norms.Frobenius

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

end Matrix
