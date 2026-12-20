/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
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

/-- A real square matrix is self-adjoint for the identity bilinear form exactly when it is
symmetric. -/
public theorem RealSymmetricMatrixSpace.mem_iff_isSymm {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↔ X.IsSymm := by
  rw [mem_selfAdjointMatricesSubmodule]
  simp [Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, Matrix.IsSymm]

/-- The submodule of real matrices self-adjoint for the identity bilinear form equals the
submodule of real symmetric matrices. -/
public theorem selfAdjointMatricesSubmodule_one_eq_symmetricMatrices (n : ℕ) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) = symmetricMatrices n := by
  apply Submodule.ext
  intro X
  rw [RealSymmetricMatrixSpace.mem_iff_isSymm, Matrix.IsSymm, mem_symmetricMatrices_iff]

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

namespace RealSymmetricMatrixSpace

/-- A real Hermitian matrix belongs to the real symmetric submodule for the identity form,
with the same underlying matrix. -/
public abbrev ofHermitian
    (X : {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian}) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨X.1, mem_iff_isSymm.mpr (Matrix.isHermitian_iff_isSymm.mp X.2)⟩

/-- Viewing a real Hermitian matrix as an element of the identity-form symmetric submodule
preserves its ordered eigenvalue function. -/
public theorem eigenvalues_ofHermitian
    (X : {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian}) :
    (mem_iff_isSymm.mp (ofHermitian X).property).isHermitian_of_real.eigenvalues =
      X.2.eigenvalues := by
  have h := (mem_iff_isSymm.mp (ofHermitian X).property).isHermitian_of_real
  exact (h.eigenvalues_eq_eigenvalues_iff X.2).2 rfl

/-- The identity matrix as an element of the real symmetric submodule. -/
@[expose] public def identity :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨1, mem_iff_isSymm.mpr Matrix.isSymm_one⟩

/-- The matrix underlying the symmetric identity is the ambient identity matrix. -/
@[simp] public theorem coe_identity :
    (identity (n := n) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  rfl

/-- The product `(XY)X` of real symmetric matrices in this order is symmetric. -/
private theorem sandwich_mem
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X.val * Y.val * X.val ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hX := mem_iff_isSymm.mp X.property
  have hY := mem_iff_isSymm.mp Y.property
  rw [mem_iff_isSymm, Matrix.IsSymm]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hX.eq, hY.eq]

/-- The ambient sandwich product `(XY)X` belongs to the real symmetric submodule. -/
@[expose] public def sandwich
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨X.val * Y.val * X.val, by exact sandwich_mem X Y⟩

/-- The matrix underlying the symmetric sandwich is the ambient product `(XY)X`. -/
@[simp] public theorem coe_sandwich
    (X Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (sandwich X Y : Matrix (Fin n) (Fin n) ℝ) = X.val * Y.val * X.val :=
  rfl

/-- The third power of a real symmetric matrix is symmetric. -/
private theorem cube_mem
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X.val ^ (3 : ℕ) ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  mem_iff_isSymm.mpr ((mem_iff_isSymm.mp X.property).pow (3 : ℕ))

/-- The ambient cube `X^3` belongs to the real symmetric submodule. -/
@[expose] public def cube
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨X.val ^ (3 : ℕ), by exact cube_mem X⟩

/-- The matrix underlying the symmetric cube is the ambient third power. -/
@[simp] public theorem coe_cube
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (cube X : Matrix (Fin n) (Fin n) ℝ) = X.val ^ (3 : ℕ) :=
  rfl

/-- Natural powers in the real symmetric submodule are induced by ambient matrix powers. -/
public instance instPowNat :
    Pow (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) ℕ where
  pow X k := ⟨X.val ^ k, mem_iff_isSymm.mpr ((mem_iff_isSymm.mp X.property).pow k)⟩

/-- Coercing a natural power of a real symmetric matrix gives its ambient matrix power. -/
@[simp] public theorem coe_pow
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (k : ℕ) :
    ((X ^ k : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) = (X : Matrix (Fin n) (Fin n) ℝ) ^ k :=
  rfl

/-- For a real symmetric matrix `X` and a natural exponent `k`, `powerTrace k X`
is the ambient trace of the symmetric power `X ^ k`. -/
public abbrev powerTrace (k : ℕ)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  Matrix.trace ((X ^ k : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ)

/- The notation for the trace of the `k`-th power of a real symmetric matrix. -/
scoped[RealSymmetricMatrixSpace] notation "π[" k "]" => RealSymmetricMatrixSpace.powerTrace k

/-- Expanding `π[k] X` gives the trace of the `k`-th power of the ambient matrix. -/
public theorem powerTrace_def (k : ℕ)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    π[k] X = Matrix.trace ((X : Matrix (Fin n) (Fin n) ℝ) ^ k) :=
  rfl

open scoped MatrixOrder

/-- The ambient functional-calculus absolute value is again a real symmetric matrix. -/
private theorem abs_mem
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    CFC.abs X.val ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [mem_iff_isSymm]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X.val)).isHermitian

/-- The absolute value of a real symmetric matrix is the ambient functional-calculus absolute
value regarded as an element of the symmetric submodule. -/
@[expose] public def abs
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨CFC.abs X.val, by exact abs_mem X⟩

/-- Coercing the symmetric absolute value to a matrix recovers the ambient functional-calculus
absolute value. -/
@[simp] public theorem coe_abs
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (abs X : Matrix (Fin n) (Fin n) ℝ) = CFC.abs X.val :=
  rfl

/-- The absolute value of a real symmetric matrix is positive semidefinite in the ambient
matrix order. -/
public theorem abs_nonneg
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ (abs X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [coe_abs]
  exact CFC.abs_nonneg X.val

end RealSymmetricMatrixSpace
