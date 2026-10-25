/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.Trace

/-!
# Symmetric real matrices

The space of real symmetric square matrices, as the self-adjoint submodule of
`Matrix (Fin n) (Fin n) ℝ`, together with the membership law and the trace-pairing
formula identifying `trace (A * B)` with the Frobenius entrywise sum.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Matrix

noncomputable section
variable {n : ℕ}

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
