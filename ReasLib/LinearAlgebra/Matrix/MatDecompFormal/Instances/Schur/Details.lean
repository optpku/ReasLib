/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecompositionSquareSubtype
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur Triangularization Details

This file contains the matrix predicates and base cases for Schur triangularization.
`HasSchur` expresses upper triangularization by invertible similarity over any field.
Algebraic closure is a sufficient hypothesis for the separate general existence theorem.
`HasUnitarySchur` expresses upper triangularization by unitary similarity over ℂ.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Components.Properties
open MatDecompFormal.Framework

variable {K ι : Type*}

/-- Matrix-level invertibility predicate used by the Schur target. -/
abbrev InvertibleMatrix [Ring K] [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι K) : Prop :=
  IsUnit P

/--
Algebraic Schur upper-triangularization target for a concrete finite square
matrix.

The similarity matrix is only required to be invertible.  This is intentionally
weaker than the usual complex unitary Schur decomposition; use
`HasUnitarySchur` for the unitary target.
-/
def HasSchur [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  ∃ P : Matrix ι ι K, ∃ T : Matrix ι ι K,
    InvertibleMatrix P ∧ IsUpperTriangular T ∧ A = P * T * P⁻¹

/--
Complex unitary Schur target.

This is deliberately separate from `HasSchur`: the witness `Q` is unitary and
the inverse is written as the conjugate transpose `Qᴴ`.
-/
def HasUnitarySchur [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop :=
  ∃ Q : Matrix ι ι ℂ, ∃ T : Matrix ι ι ℂ,
    IsUnitaryMatrix Q ∧ IsUpperTriangular T ∧ A = Q * T * Qᴴ

/-- A complex unitary matrix is a unit in the matrix ring. -/
lemma invertibleMatrix_of_isUnitaryMatrix
    [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : IsUnitaryMatrix Q) :
    InvertibleMatrix Q := by
  have hmem := (isUnitaryMatrix_iff_mem_unitaryGroup Q).mp hQ
  exact Unitary.isUnit_coe (U := ⟨Q, hmem⟩)

/-- The unitary Schur target implies the algebraic invertible-similarity target. -/
theorem hasSchur_of_hasUnitarySchur
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} (hA : HasUnitarySchur A) :
    HasSchur A := by
  rcases hA with ⟨Q, T, hQ, hT, hEq⟩
  refine ⟨Q, T, invertibleMatrix_of_isUnitaryMatrix hQ, hT, ?_⟩
  have hQinv : Q⁻¹ = Qᴴ := by
    apply Matrix.inv_eq_right_inv
    exact hQ.2
  simpa [hQinv] using hEq

/-- Universe-level predicate used by the square-subtype induction framework. -/
def Schur_P [Field K] (x : SquareUniverse K) : Prop :=
  HasSchur x.A

/-- The algebraic Schur predicate restricted to the positive square universe. -/
def Schur_P_sub [Field K] (x_sub : PosSquareUniverse K) : Prop :=
  Schur_P (x_sub : SquareUniverse K)

/-- On the positive square universe, the restricted algebraic Schur predicate is
equivalent to the square-universe predicate on the underlying element. -/
@[simp] theorem schur_P_compat [Field K] (x_sub : PosSquareUniverse K) :
    Schur_P_sub x_sub ↔ Schur_P (x_sub : SquareUniverse K) :=
  Iff.rfl

/-- Universe-level predicate for the complex unitary Schur target. -/
def UnitarySchur_P (x : SquareUniverse ℂ) : Prop :=
  HasUnitarySchur x.A

/-- The complex unitary Schur predicate restricted to the positive square universe. -/
def UnitarySchur_P_sub (x_sub : PosSquareUniverse ℂ) : Prop :=
  UnitarySchur_P (x_sub : SquareUniverse ℂ)

/-- On the positive square universe, the restricted unitary Schur predicate is
equivalent to the square-universe predicate on the underlying element. -/
@[simp] theorem unitarySchur_P_compat (x_sub : PosSquareUniverse ℂ) :
    UnitarySchur_P_sub x_sub ↔ UnitarySchur_P (x_sub : SquareUniverse ℂ) :=
  Iff.rfl

/-- The identity matrix is a unit in the square matrix ring. -/
lemma invertibleMatrix_one [Field K] [Fintype ι] [DecidableEq ι] :
    InvertibleMatrix (1 : Matrix ι ι K) := by
  exact isUnit_one

/-- Any square matrix on a subsingleton index type has a trivial Schur witness. -/
lemma base_schur_subsingleton
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Subsingleton ι]
    (A : Matrix ι ι K) :
    HasSchur A := by
  refine ⟨1, A, invertibleMatrix_one, isUpperTriangular_of_subsingleton A, ?_⟩
  simp

/-- Base case for zero-dimensional square universes. -/
lemma base_schur_zero_dim_sq [Field K]
    {x : SquareUniverse K} (h_zero : Fintype.card x.ι = 0) :
    HasSchur x.A := by
  have hsub : Subsingleton x.ι := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [h_zero]
    exact Nat.zero_le 1)
  exact @base_schur_subsingleton K x.ι _ _ _ _ hsub x.A

/-- Any square matrix on a subsingleton index type has a trivial unitary Schur witness. -/
lemma base_unitarySchur_subsingleton
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Subsingleton ι]
    (A : Matrix ι ι ℂ) :
    HasUnitarySchur A := by
  refine ⟨1, A, isUnitaryMatrix_one, isUpperTriangular_of_subsingleton A, ?_⟩
  simp

/-- Base case for zero-dimensional square universes in the unitary Schur target. -/
lemma base_unitarySchur_zero_dim_sq
    {x : SquareUniverse ℂ} (h_zero : Fintype.card x.ι = 0) :
    HasUnitarySchur x.A := by
  have hsub : Subsingleton x.ι := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [h_zero]
    exact Nat.zero_le 1)
  exact @base_unitarySchur_subsingleton x.ι _ _ _ hsub x.A

end MatDecompFormal.Instances
