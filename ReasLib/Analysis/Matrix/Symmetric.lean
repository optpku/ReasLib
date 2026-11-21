module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Symmetric real matrices

The space of real symmetric square matrices, as the self-adjoint submodule of
`Matrix (Fin n) (Fin n) ℝ`, together with the membership law and the trace-pairing
formula identifying `trace (A * B)` with the Frobenius entrywise sum.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Matrix

noncomputable section

/-- A real symmetric matrix is Hermitian. -/
public theorem Matrix.IsSymm.isHermitian_of_real {ι : Type*} {X : Matrix ι ι ℝ}
    (hX : X.IsSymm) : X.IsHermitian := by
  -- Over `ℝ`, Hermitian matrices are exactly symmetric matrices because conjugation is trivial.
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using! hX


/-- A positive-definite real matrix is symmetric. -/
public theorem Matrix.PosDef.isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using! hA.isHermitian

variable {n : ℕ}

/-- The real symmetric `n × n` matrices form the self-adjoint submodule of
`Matrix (Fin n) (Fin n) ℝ`. -/
public abbrev symmetricMatrices (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- A real square matrix belongs to `symmetricMatrices n` exactly when it equals its transpose. -/
public theorem mem_symmetricMatrices_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ symmetricMatrices n ↔ Aᵀ = A := by
  change IsSelfAdjoint A ↔ Aᵀ = A
  rw [← Matrix.isHermitian_iff_isSelfAdjoint]
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For symmetric real matrices, the trace of the product equals the entrywise Frobenius sum. -/
public theorem matrixDotProduct_eq_sum_mul_symmetricMatrices
    (A B : symmetricMatrices n) :
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = A := by
    change star (A : Matrix (Fin n) (Fin n) ℝ) = A
    exact A.property
  calc
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ)ᵀ * (B : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hA]
    _ = ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j :=
      trace_transpose_mul_eq_sum_entrywise_mul
        (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)

/-- The real rank-one matrix `vvᵀ` belongs to the space of real symmetric matrices. -/
public theorem rankOneMatrix_mem_symmetricMatrices (v : EuclideanSpace ℝ (Fin n)) :
    vecMulVec v v ∈ symmetricMatrices n := by
  rw [mem_symmetricMatrices_iff]
  simp

/-- `symmetricRankOne v` is the symmetric rank-one matrix `vvᵀ`, regarded as an element of
`symmetricMatrices n`. -/
@[expose] public def symmetricRankOne (v : EuclideanSpace ℝ (Fin n)) : symmetricMatrices n :=
  ⟨vecMulVec v v, rankOneMatrix_mem_symmetricMatrices v⟩

/-- Coercing `symmetricRankOne v` to a matrix recovers the rank-one matrix `vvᵀ`. -/
@[simp] public theorem coe_symmetricRankOne (v : EuclideanSpace ℝ (Fin n)) :
    ((symmetricRankOne v : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ) = vecMulVec v v :=
  rfl

/-- The Riesz pairing with a symmetric rank-one matrix equals the difference of the
corresponding quadratic forms. -/
public theorem symmetricRankOneDualPairing_sub_eq
    (v : EuclideanSpace ℝ (Fin n)) (X Y : symmetricMatrices n) :
    ((InnerProductSpace.toDualMap ℝ (symmetricMatrices n) (symmetricRankOne v) :
        Module.Dual ℝ (symmetricMatrices n)) (Y - X) : ℝ) =
      dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
        dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  -- Move the Riesz pairing to the inherited Frobenius inner product on the symmetric subspace.
  change inner ℝ (symmetricRankOne v) (Y - X) =
    dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
      dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)
  -- Work in the ambient matrix space, where the inner product is the trace pairing.
  calc
    inner ℝ (symmetricRankOne v) (Y - X) = inner ℝ (Y - X) (symmetricRankOne v) := by
      rw [real_inner_comm]
    _ = Matrix.trace
          ((((symmetricRankOne v : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (((Y - X : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ))) := by
      change inner ℝ (((Y - X : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ))
        (((symmetricRankOne v : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ)) = _
      simpa using
        (Matrix.inner_eq_trace_transpose_mul
          (((Y - X : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ))
          (((symmetricRankOne v : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ)))
    _ = dotProduct v ((((Y : Matrix (Fin n) (Fin n) ℝ) -
          (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v)) := by
      have hsub :
          (((Y - X : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ)) =
            (Y : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) :=
        rfl
      rw [coe_symmetricRankOne, transpose_vecMulVec, Matrix.trace_mul_comm,
        Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      rw [hsub]
    _ = dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
          dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
