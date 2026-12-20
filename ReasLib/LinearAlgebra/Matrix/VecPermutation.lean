/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Permutation between matrix vectorization orders

Unflattening an index into a pair, swapping its coordinates, and
flattening again defines the column-to-row reindexing permutation.
Multiplication by the corresponding permutation matrix composes a
column vector with the forward permutation. Multiplying a row vector
by that matrix composes it with the inverse permutation.
-/

@[expose] public section

universe u

namespace Matrix

/-- The column-to-row reindexing permutation on `Fin (n_y * n_x)` obtained by
unflattening with `finProdFinEquiv.symm`, swapping the two coordinates, and
flattening again after identifying `n_x * n_y = n_y * n_x`. -/
def vecTransposePerm (n_x n_y : ℕ) : Equiv.Perm (Fin (n_y * n_x)) :=
  (((finProdFinEquiv : Fin n_y × Fin n_x ≃ Fin (n_y * n_x)).symm).trans
      (Equiv.prodComm (Fin n_y) (Fin n_x))).trans
    ((finProdFinEquiv : Fin n_x × Fin n_y ≃ Fin (n_x * n_y)).trans
      (finCongr (Nat.mul_comm n_x n_y)))

/-- The permutation matrix of the column-to-row reindexing on `Fin (n_y * n_x)`,
with entries in a type with zero and one. -/
abbrev vecTransposePermMatrix (R : Type u) [Zero R] [One R] (n_x n_y : ℕ) :
    Matrix (Fin (n_y * n_x)) (Fin (n_y * n_x)) R :=
  (Matrix.vecTransposePerm n_x n_y).permMatrix R

/-- The complex column-to-row permutation matrix has Kronecker-delta entries.
In row `i`, the entry is one at the column given by the forward permutation
of `i` and zero at every other column. -/
theorem vecTransposePermMatrix_apply
    (n_x n_y : ℕ) (i j : Fin (n_y * n_x)) :
    Matrix.vecTransposePermMatrix ℂ n_x n_y i j =
      if j = Matrix.vecTransposePerm n_x n_y i then 1 else 0 := by
  simp [Matrix.vecTransposePermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, eq_comm]

/-- Multiplying a vector by the column-to-row permutation matrix composes it with
the forward column-to-row permutation. -/
theorem vecTransposePermMatrix_mulVec
    (R : Type u) [CommRing R] (n_x n_y : ℕ) (v : Fin (n_y * n_x) → R) :
    Matrix.vecTransposePermMatrix R n_x n_y *ᵥ v = v ∘ Matrix.vecTransposePerm n_x n_y := by
  have h :
      (Matrix.vecTransposePerm n_x n_y).permMatrix R *ᵥ v =
        v ∘ Matrix.vecTransposePerm n_x n_y :=
    Matrix.permMatrix_mulVec (Matrix.vecTransposePerm n_x n_y)
  simpa [Matrix.vecTransposePermMatrix] using h

/-- Right-multiplying by the column-to-row permutation matrix composes a row vector
with the inverse column-to-row permutation. -/
theorem vecMul_vecTransposePermMatrix
    (R : Type u) [CommRing R] (n_x n_y : ℕ) (v : Fin (n_y * n_x) → R) :
    v ᵥ* Matrix.vecTransposePermMatrix R n_x n_y =
      v ∘ (Matrix.vecTransposePerm n_x n_y).symm := by
  -- Reuse the generic row-vector action of a permutation matrix.
  have h :
      v ᵥ* (Matrix.vecTransposePerm n_x n_y).permMatrix R =
        v ∘ (Matrix.vecTransposePerm n_x n_y).symm :=
    Matrix.vecMul_permMatrix (σ := Matrix.vecTransposePerm n_x n_y)
  simpa [Matrix.vecTransposePermMatrix] using h

end Matrix
