/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Data.Real.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Star.Module
open Matrix
noncomputable section

/-- The set of positive semidefinite real `n × n` matrices. -/
@[expose] public def positiveSemidefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef

/-- The set of positive definite real `n × n` matrices. -/
@[expose] public def positiveDefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosDef

/-- The set of real `n × n` matrices whose negations are positive semidefinite. -/
@[expose] public def negativeSemidefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosSemidef

/-- The set of real `n × n` matrices whose negations are positive definite. -/
@[expose] public def negativeDefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosDef

/-- A real matrix belongs to `𝕊_+^n` exactly when it is positive semidefinite. -/
public theorem mem_positiveSemidefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_{++}^n` exactly when it is positive definite. -/
public theorem mem_positiveDefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveDefiniteMatrices n ↔ A.PosDef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_-^n` exactly when its negation is positive semidefinite. -/
public theorem mem_negativeSemidefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_{--}^n` exactly when its negation is positive definite. -/
public theorem mem_negativeDefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef :=
  Iff.rfl

/-- Every positive definite real matrix is positive semidefinite. -/
public theorem positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices (n : ℕ) :
    positiveDefiniteMatrices n ⊆ positiveSemidefiniteMatrices n :=
  fun _ hA ↦ hA.posSemidef

/-- Every positive semidefinite real matrix belongs to the symmetric matrix space `𝕊^n`. -/
public theorem positiveSemidefiniteMatrices_subset_symmetricMatrices (n : ℕ) :
    positiveSemidefiniteMatrices n ⊆
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro A hA
  change IsSelfAdjoint A
  exact hA.isHermitian.isSelfAdjoint

