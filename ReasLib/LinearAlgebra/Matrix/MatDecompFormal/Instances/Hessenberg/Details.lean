/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Mul
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecomposition

/-!
# Hessenberg Details

This file defines upper Hessenberg reduction over a semiring and its boundary
variant, in which the same similarity concentrates an auxiliary column at the
least index. It also gives the subsingleton cases and similarity transport.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- Order rank of an index in a finite linear order. -/
noncomputable def finiteOrderRank (ι : Type*) [Fintype ι] [LinearOrder ι] (i : ι) : Nat :=
  Fintype.card { j : ι // j < i }

/--
Upper Hessenberg zero pattern: entries strictly below the first subdiagonal
vanish. The condition is phrased using the finite-order rank so it works for
arbitrary finite linearly ordered index types.
-/
def IsUpperHessenberg
    {ι R : Type*} [Fintype ι] [LinearOrder ι] [Zero R]
    (H : Matrix ι ι R) : Prop :=
  ∀ i j, finiteOrderRank ι j + 1 < finiteOrderRank ι i → H i j = 0

/-- A two-sided inverse witness for a square matrix. -/
def HasMatrixInverse
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (P Pinv : Matrix ι ι R) : Prop :=
  Pinv * P = 1 ∧ P * Pinv = 1

/-- A square matrix over a field is a unit if it has a two-sided inverse. -/
lemma invertibleMatrix_of_hasMatrixInverse
    {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pinv : Matrix ι ι K}
    (hInv : HasMatrixInverse P Pinv) :
    IsUnit P := by
  exact ⟨⟨P, Pinv, hInv.2, hInv.1⟩, rfl⟩

/-- The product `P * S` has two-sided inverse `Sinv * Pinv` when `Pinv` and
`Sinv` are two-sided inverses of `P` and `S`, respectively. -/
theorem HasMatrixInverse.mul
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {P Pinv S Sinv : Matrix ι ι R}
    (hInv : HasMatrixInverse P Pinv) (hSInv : HasMatrixInverse S Sinv) :
    HasMatrixInverse (P * S) (Sinv * Pinv) := by
  constructor
  · calc
      (Sinv * Pinv) * (P * S) = Sinv * (Pinv * P) * S := by
        simp [Matrix.mul_assoc]
      _ = Sinv * S := by rw [hInv.1, Matrix.mul_one]
      _ = 1 := hSInv.1
  · calc
      (P * S) * (Sinv * Pinv) = P * (S * Sinv) * Pinv := by
        simp [Matrix.mul_assoc]
      _ = P * Pinv := by rw [hSInv.2, Matrix.mul_one]
      _ = 1 := hInv.2

/--
Hessenberg reduction target: `A` is similar to an upper Hessenberg matrix.

The target is stated over a semiring with an explicit inverse witness rather
than using a field-level matrix inverse operation. The step oracle can later
construct these witnesses from elementary field transformations.
-/
def HasHessenberg
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]
    (A : Matrix ι ι R) : Prop :=
  ∃ P : Matrix ι ι R, ∃ Pinv : Matrix ι ι R, ∃ H : Matrix ι ι R,
    HasMatrixInverse P Pinv ∧
    IsUpperHessenberg H ∧
    A = P * H * Pinv

/-- Universe-level Hessenberg predicate used by the square subtype driver. -/
def Hessenberg_P {R : Type*} [Semiring R] (x : SquareUniverse R) : Prop :=
  HasHessenberg x.A

/--
A square matrix on a varying finite linearly ordered index type, paired with
a single column on the same index type. For a tail block, the column can record
the parent matrix's lower-left boundary column, which transforms by left
multiplication by the inverse of the tail similarity.
-/
def HessenbergBoundaryUniverse.{i, r} (R : Type r) :=
  Σ x : SquareUniverse.{r, i} R, Matrix x.ι Unit R

namespace HessenbergBoundaryUniverse

/-- The common index type of the square matrix and the boundary column. -/
def ι {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) : Type u :=
  x.1.ι

/-- The stored finite enumeration of the common index type. -/
instance fintype_ι {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) :
    Fintype x.ι :=
  x.1.fintype_ι

/-- The stored decidable equality on the common index type. -/
instance decEq_ι {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) :
    DecidableEq x.ι :=
  x.1.decEq_ι

/-- The stored linear order on the common index type. -/
instance linOrder_ι {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) :
    LinearOrder x.ι :=
  x.1.linOrder_ι

/-- The square matrix on the common index type. -/
def A {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) : Matrix x.ι x.ι R :=
  x.1.A

/-- The boundary column on the common index type, with its single column indexed by `Unit`. -/
def c {R : Type v} (x : HessenbergBoundaryUniverse.{u, v} R) : Matrix x.ι Unit R :=
  x.2

/-- Package a square matrix and a boundary column with their common index instances. -/
def ofMatrixColumn {R : Type v} {ι : Type u}
    [fι : Fintype ι] [dι : DecidableEq ι] [oι : LinearOrder ι]
    (A : Matrix ι ι R) (c : Matrix ι Unit R) : HessenbergBoundaryUniverse.{u, v} R :=
  ⟨SquareUniverse.ofMatrixWith fι dι oι A, c⟩

section

variable {R : Type v} {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  (M : Matrix ι ι R) (col : Matrix ι Unit R)

/-- Packaging a matrix and a boundary column recovers their common index type. -/
@[simp] theorem ofMatrixColumn_ι : (ofMatrixColumn M col).ι = ι := rfl

/-- Packaging a matrix and a boundary column preserves the finite enumeration. -/
@[simp] theorem ofMatrixColumn_fintype_ι :
    (ofMatrixColumn M col).fintype_ι = (inferInstance : Fintype ι) := rfl

/-- Packaging a matrix and a boundary column preserves the linear order. -/
@[simp] theorem ofMatrixColumn_linOrder_ι :
    (ofMatrixColumn M col).linOrder_ι = (inferInstance : LinearOrder ι) := rfl

/-- Packaging a matrix and a boundary column preserves the square matrix. -/
@[simp] theorem ofMatrixColumn_A : (ofMatrixColumn M col).A = M := rfl

/-- Packaging a matrix and a boundary column preserves the column. -/
@[simp] theorem ofMatrixColumn_c : (ofMatrixColumn M col).c = col := rfl

end

end HessenbergBoundaryUniverse

/-- Square matrices with a boundary column whose common index type has positive cardinality. -/
abbrev PosHessenbergBoundaryUniverse (R : Type*) :=
  { x : HessenbergBoundaryUniverse.{u} R // 0 < Fintype.card x.ι }

/--
Boundary-aware Hessenberg target.

Besides reducing `A` to Hessenberg form, the same similarity must transform the
boundary column into a first-entry-only shape. This is the invariant needed for
concrete recursive lifting.
-/
def HasHessenbergBoundary
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι] [Semiring R]
    (A : Matrix ι ι R) (c : Matrix ι Unit R) : Prop :=
  ∃ P : Matrix ι ι R, ∃ Pinv : Matrix ι ι R, ∃ H : Matrix ι ι R,
    HasMatrixInverse P Pinv ∧
    IsUpperHessenberg H ∧
    A = P * H * Pinv ∧
    ∀ i : ι, i ≠ headElem (α := ι) → (Pinv * c) i () = 0

/-- On a nonempty common index type, the matrix admits an upper Hessenberg
similarity whose inverse sends the boundary column to one supported at the
least index. On an empty index type the condition is vacuous. -/
def HessenbergBoundary_P {R : Type*} [Semiring R]
    (x : HessenbergBoundaryUniverse R) : Prop :=
  ∀ (h : Nonempty x.ι), HasHessenbergBoundary (hne := h) x.A x.c

/-- Every square matrix on a subsingleton index type is upper Hessenberg. -/
lemma isUpperHessenberg_subsingleton
    {ι R : Type*} [Fintype ι] [LinearOrder ι] [Zero R] [Subsingleton ι]
    (H : Matrix ι ι R) :
    IsUpperHessenberg H := by
  intro i j hij
  have hji : j = i := Subsingleton.elim j i
  rw [hji] at hij
  have hlt_self : finiteOrderRank ι i < finiteOrderRank ι i :=
    lt_trans (Nat.lt_succ_self _) hij
  exact False.elim (Nat.lt_irrefl _ hlt_self)

/-- Subsingleton matrices have the trivial Hessenberg decomposition. -/
theorem base_hessenberg_subsingleton
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]
    [Subsingleton ι] (A : Matrix ι ι R) :
    HasHessenberg A := by
  refine ⟨1, 1, A, ?_, ?_, ?_⟩
  · constructor <;> simp
  · exact isUpperHessenberg_subsingleton A
  · simp

/-- Subsingleton matrices with a zero boundary column satisfy the boundary target. -/
theorem base_hessenbergBoundary_subsingleton
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Semiring R] [Subsingleton ι] (A : Matrix ι ι R) :
    HasHessenbergBoundary A (0 : Matrix ι Unit R) := by
  refine ⟨1, 1, A, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp
  · exact isUpperHessenberg_subsingleton A
  · simp
  · intro i hi
    exact False.elim (hi (Subsingleton.elim _ _))

/--
Transport a Hessenberg witness backward across an invertible similarity.

If `B = Pinv * A * P` and `B` is Hessenberg-similar, then so is `A`.
-/
theorem hessenberg_transport_similarity
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]
    (P Pinv : Matrix ι ι R) (A B : Matrix ι ι R)
    (hInv : HasMatrixInverse P Pinv)
    (hB : B = Pinv * A * P)
    (hHess : HasHessenberg B) :
    HasHessenberg A := by
  rcases hHess with ⟨S, Sinv, H, hSInv, hH, hEqB⟩
  refine ⟨P * S, Sinv * Pinv, H, hInv.mul hSInv, hH, ?_⟩
  · have hA_back : A = P * B * Pinv := by
      calc
        A = (P * Pinv) * A * (P * Pinv) := by
          simp [hInv.2]
        _ = P * (Pinv * A * P) * Pinv := by
          simp [Matrix.mul_assoc]
        _ = P * B * Pinv := by
          rw [← hB]
    calc
      A = P * B * Pinv := hA_back
      _ = P * (S * H * Sinv) * Pinv := by
        rw [hEqB]
      _ = (P * S) * H * (Sinv * Pinv) := by
        simp [Matrix.mul_assoc]

end MatDecompFormal.Instances
