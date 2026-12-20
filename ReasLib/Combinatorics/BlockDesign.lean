/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import ReasLib.Optimization.IntegerProgramming.ZeroOne
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Block designs as incidence matrices

A binary incidence matrix records which points belong to which blocks.
`Matrix.HasBlockDesignParameters` requires each point to lie in `r` blocks, each block
to contain `k` points, and each pair of distinct points to lie together in `λ` blocks.

The module constructs a cyclic incidence matrix for the Fano plane using the
offsets `0`, `1`, and `3` modulo seven and verifies the parameters `(3, 3, 1)`.
-/

open scoped BigOperators

@[expose] public section

open ReasLib.Optimization.IntegerProgramming

namespace Matrix

/-- A `v × b` binary matrix has row sum `r`, column sum `k`, and row scalar product `λ` between
distinct rows when every entry is `0` or `1`, each row contains exactly `r` ones, each column
contains exactly `k` ones, and any two distinct rows intersect in exactly `λ` columns. -/
def HasBlockDesignParameters
    {v b : ℕ} (A : Matrix (Fin v) (Fin b) ℕ) (r k lam : ℕ) : Prop :=
  is_zero_one_family (fun ij : Fin v × Fin b ↦ A ij.1 ij.2) ∧
    (∀ i, ∑ j, A i j = r) ∧
      (∀ j, ∑ i, A i j = k) ∧
        ∀ i i' : Fin v, i ≠ i' → dotProduct (A i) (A i') = lam

/-- The block design parameters are equivalent to binary entries, constant row and column sums,
and constant dot product between distinct rows. -/
theorem hasBlockDesignParameters_iff
    {v b : ℕ} {A : Matrix (Fin v) (Fin b) ℕ} {r k lam : ℕ} :
    Matrix.HasBlockDesignParameters A r k lam ↔
      is_zero_one_family (fun ij : Fin v × Fin b ↦ A ij.1 ij.2) ∧
        (∀ i, ∑ j, A i j = r) ∧
          (∀ j, ∑ i, A i j = k) ∧
            ∀ i i' : Fin v, i ≠ i' → dotProduct (A i) (A i') = lam :=
  Iff.rfl

namespace HasBlockDesignParameters

/-- Every entry of a matrix with block design parameters is binary. -/
theorem entries
    {v b : ℕ} {A : Matrix (Fin v) (Fin b) ℕ} {r k lam : ℕ}
    (hA : Matrix.HasBlockDesignParameters A r k lam) :
    is_zero_one_family (fun ij : Fin v × Fin b ↦ A ij.1 ij.2) :=
  hA.1

/-- Every row of a matrix with block design parameters has sum `r`. -/
theorem row_sum
    {v b : ℕ} {A : Matrix (Fin v) (Fin b) ℕ} {r k lam : ℕ}
    (hA : Matrix.HasBlockDesignParameters A r k lam) (i : Fin v) :
    ∑ j, A i j = r :=
  hA.2.1 i

/-- Every column of a matrix with block design parameters has sum `k`. -/
theorem col_sum
    {v b : ℕ} {A : Matrix (Fin v) (Fin b) ℕ} {r k lam : ℕ}
    (hA : Matrix.HasBlockDesignParameters A r k lam) (j : Fin b) :
    ∑ i, A i j = k :=
  hA.2.2.1 j

/-- Distinct rows of a matrix with block design parameters have dot product `λ`. -/
theorem row_dotProduct
    {v b : ℕ} {A : Matrix (Fin v) (Fin b) ℕ} {r k lam : ℕ}
    (hA : Matrix.HasBlockDesignParameters A r k lam) {i i' : Fin v} (hii' : i ≠ i') :
    dotProduct (A i) (A i') = lam :=
  hA.2.2.2 i i' hii'

end HasBlockDesignParameters

end Matrix

namespace BlockDesign

/-- The cyclic `7 × 7` incidence matrix whose `i`th row has ones in columns
`i`, `i + 1`, and `i + 3` modulo `7`. -/
def cyclicFanoIncidenceMatrix : Matrix (Fin 7) (Fin 7) ℕ :=
  fun i j ↦
    if j.1 = i.1 ∨ j.1 = (i.1 + 1) % 7 ∨ j.1 = (i.1 + 3) % 7 then 1 else 0

/-- The cyclic `7 × 7` incidence matrix has three ones in each row and column, and any two
distinct rows have dot product one. -/
theorem cyclicFanoIncidenceMatrix_hasParameters :
    Matrix.HasBlockDesignParameters cyclicFanoIncidenceMatrix 3 3 1 := by
  rw [Matrix.hasBlockDesignParameters_iff, is_zero_one_family_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end BlockDesign
