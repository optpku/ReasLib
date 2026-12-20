/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.Schema
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecomposition

/-!
# LU Details

This file contains the LU schema and base cases. LU is the no-pivot analogue of
PLU, so the recursive theorem consumes an explicit no-pivot readiness predicate.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Properties
open MatDecompFormal.Framework

section Presentation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]

/-- The LU schema for a finite square matrix `A` specifies a unit lower triangular
factor `L` and an upper triangular factor `U` with `A = L * U`. -/
def LU_Schema : DecompositionSchema ι ι R where
  Factors := Matrix ι ι R × Matrix ι ι R
  property := fun (L, U) =>
    IsUnitLowerTriangular L ∧ IsUpperTriangular U
  equation := fun A (L, U) => A = L * U

/-- `HasLU A` asserts that the finite square matrix `A` is a product of a unit lower
triangular matrix and an upper triangular matrix, in that order. -/
def HasLU (A : Matrix ι ι R) : Prop :=
  HasDecomposition LU_Schema A

/-- A finite square matrix `A` admits an LU decomposition exactly when there are
factors `L` and `U` with `L` unit lower triangular, `U` upper triangular, and
`A = L * U`. -/
theorem hasLU_iff (A : Matrix ι ι R) :
    HasLU A ↔ ∃ L U : Matrix ι ι R,
      IsUnitLowerTriangular L ∧ IsUpperTriangular U ∧ A = L * U := by
  change (∃ p : Matrix ι ι R × Matrix ι ι R,
    (IsUnitLowerTriangular p.1 ∧ IsUpperTriangular p.2) ∧ A = p.1 * p.2) ↔ _
  constructor
  · rintro ⟨⟨L, U⟩, ⟨hL, hU⟩, hA⟩
    exact ⟨L, U, hL, hU, hA⟩
  · rintro ⟨L, U, hL, hU, hA⟩
    exact ⟨(L, U), ⟨hL, hU⟩, hA⟩

end Presentation

/-- Any square matrix on a subsingleton index type has a trivial LU decomposition. -/
lemma base_lu_subsingleton
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]
    [Subsingleton ι] (A : Matrix ι ι R) :
    HasLU A := by
  refine ⟨(1, A), ?_, ?_⟩
  · constructor
    · exact isUnitLowerTriangular_one
    · exact isUpperTriangular_of_subsingleton A
  · simp [LU_Schema]

/-- A packaged square matrix admits an LU decomposition when its stored index
enumeration has cardinality zero. -/
lemma base_lu_zero_dim_sq {R : Type*} [Semiring R]
    {x : SquareUniverse R} (h_zero : Fintype.card x.ι = 0) :
    HasLU x.A := by
  have h_empty : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp h_zero
  have h_subsingleton : Subsingleton x.ι := ⟨fun i _ => (h_empty.false i).elim⟩
  exact @base_lu_subsingleton x.ι R (SquareUniverse.fintype_ι x)
    (SquareUniverse.decEq_ι x) (SquareUniverse.linOrder_ι x) _ h_subsingleton x.A

end MatDecompFormal.Instances
