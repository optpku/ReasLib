/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Symmetric matrices and their rank-one generators

Correlation vertices use indicator vectors. Rank-one tests for positive
semidefiniteness allow an arbitrary vector.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The real symmetric matrices, viewed as the matrices self-adjoint for the identity form. -/
abbrev Space (n : ℕ) : Type :=
  ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The rank-one matrix `u uᵀ` is symmetric. -/
lemma isSymm_vecMulVec_self (u : Fin n → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  -- Each entry is `u i * u j`, so commutativity swaps the indices.
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- The canonical symmetric rank-one generator `u uᵀ`. -/
def rankOne (u : Fin n → ℝ) : Space n :=
  ⟨Matrix.vecMulVec u u, mem_iff_isSymm.mpr (isSymm_vecMulVec_self u)⟩

/-- The ambient symmetric matrix underlying a point of the symmetric matrix space. -/
def Space.toMatrix {n : ℕ} (x : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  x.1

/-- Every point of the symmetric matrix space has a symmetric underlying real matrix. -/
theorem Space.isSymm {n : ℕ} (x : Space n) : x.1.IsSymm :=
  RealSymmetricMatrixSpace.mem_iff_isSymm.mp x.property

/-- The ambient matrix projection preserves addition in the symmetric matrix space. -/
@[simp] theorem Space.toMatrix_add {n : ℕ} (x y : Space n) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix :=
  rfl

/-- The ambient matrix projection preserves real scalar multiplication. -/
@[simp] theorem Space.toMatrix_smul {n : ℕ} (a : ℝ) (x : Space n) :
    (a • x).toMatrix = a • x.toMatrix :=
  rfl

end RealSymmetricMatrixSpace
