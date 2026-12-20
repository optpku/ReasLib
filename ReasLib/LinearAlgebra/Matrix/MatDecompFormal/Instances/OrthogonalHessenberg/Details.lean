/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg.Boundary
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Details

/-!
# Unitary Hessenberg reduction

This file defines the complex unitary Hessenberg targets, with and without a
protected boundary column, and proves laws for their witnesses.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- The complex matrix `A` admits a unitary matrix `Q` and an upper Hessenberg
matrix `H` with `A = Q * H * Qᴴ`. -/
def HasUnitaryHessenberg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop :=
  ∃ Q : Matrix ι ι ℂ, ∃ H : Matrix ι ι ℂ,
    IsUnitaryMatrix Q ∧
    IsUpperHessenberg H ∧
    A = Q * H * Qᴴ

/-- The string `tag` satisfies `tag = tag`, and there exist a unitary matrix `Q`
and an upper Hessenberg matrix `H` with `A = Q * H * Qᴴ`. -/
def UnitaryHessenbergWitnessData
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) (A : Matrix ι ι ℂ) : Prop :=
  tag = tag ∧ ∃ Q : Matrix ι ι ℂ, ∃ H : Matrix ι ι ℂ,
    IsUnitaryMatrix Q ∧
    IsUpperHessenberg H ∧
    A = Q * H * Qᴴ

/-- The tagged proposition asserts `tag = tag` and the existence of a unitary
Hessenberg factorization of `A`. -/
abbrev UnitaryHessenbergTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) (A : Matrix ι ι ℂ) : Prop :=
  UnitaryHessenbergWitnessData tag A

/-- A tagged unitary Hessenberg witness gives the same factorization of `A`
after dropping the reflexive tag equality. -/
theorem hasUnitaryHessenberg_of_witnessData
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {tag : String} {A : Matrix ι ι ℂ} :
    UnitaryHessenbergWitnessData tag A → HasUnitaryHessenberg A := by
  intro hA
  rcases hA with ⟨_htag, Q, H, hQ, hH, hEq⟩
  exact ⟨Q, H, hQ, hH, hEq⟩

/-- A unitary Hessenberg factorization of `A` yields tagged witness data for any
supplied string `tag`. -/
theorem witnessData_of_hasUnitaryHessenberg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) {A : Matrix ι ι ℂ} :
    HasUnitaryHessenberg A → UnitaryHessenbergWitnessData tag A := by
  intro hA
  rcases hA with ⟨Q, H, hQ, hH, hEq⟩
  exact ⟨rfl, Q, H, hQ, hH, hEq⟩

/-- On a nonempty index type, there exist a unitary matrix `Q` and an upper
Hessenberg matrix `H` with `A = Q * H * Qᴴ` such that the protected boundary
column `Qᴴ * c` vanishes away from the least index. -/
def HasUnitaryHessenbergBoundary
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι]
    (A : Matrix ι ι ℂ) (c : Matrix ι Unit ℂ) : Prop :=
  ∃ Q : Matrix ι ι ℂ, ∃ H : Matrix ι ι ℂ,
    IsUnitaryMatrix Q ∧
    IsUpperHessenberg H ∧
    A = Q * H * Qᴴ ∧
    ∀ i : ι, i ≠ headElem (α := ι) → (Qᴴ * c) i () = 0

/-- The stored square matrix `x.A` equals `Q * H * Qᴴ` for some unitary matrix
`Q` and upper Hessenberg matrix `H`. -/
def UnitaryHessenberg_P (x : SquareUniverse ℂ) : Prop :=
  HasUnitaryHessenberg x.A

/-- If the stored index type is nonempty, there exist a unitary matrix `Q` and
an upper Hessenberg matrix `H` with `x.A = Q * H * Qᴴ` such that `Qᴴ * x.c`
vanishes away from the least index. The condition is vacuous on an empty index type. -/
def UnitaryHessenbergBoundary_P (x : HessenbergBoundaryUniverse.{u} ℂ) : Prop :=
  ∀ (h : Nonempty x.ι), HasUnitaryHessenbergBoundary (hne := h) x.A x.c

/-- A unitary matrix gives the explicit inverse witness used by ordinary Hessenberg. -/
theorem hasMatrixInverse_of_isUnitaryMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : IsUnitaryMatrix Q) :
    HasMatrixInverse Q Qᴴ :=
  hQ

/-- Forget the unitary condition from a unitary Hessenberg witness. -/
theorem hasHessenberg_of_hasUnitaryHessenberg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} :
    HasUnitaryHessenberg A → HasHessenberg A := by
  intro hA
  rcases hA with ⟨Q, H, hQ, hH, hEq⟩
  exact ⟨Q, Qᴴ, H, hasMatrixInverse_of_isUnitaryMatrix hQ, hH, hEq⟩

/-- Forget the protected boundary-column condition from a unitary boundary witness. -/
theorem hasUnitaryHessenberg_of_hasUnitaryHessenbergBoundary
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {c : Matrix ι Unit ℂ} :
    HasUnitaryHessenbergBoundary A c → HasUnitaryHessenberg A := by
  intro h
  rcases h with ⟨Q, H, hQ, hHess, hEq, _hBoundary⟩
  exact ⟨Q, H, hQ, hHess, hEq⟩

/-- Forget the unitary condition from a boundary unitary Hessenberg witness. -/
theorem hasHessenbergBoundary_of_hasUnitaryHessenbergBoundary
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {c : Matrix ι Unit ℂ} :
    HasUnitaryHessenbergBoundary A c → HasHessenbergBoundary A c := by
  intro hA
  rcases hA with ⟨Q, H, hQ, hH, hEq, hBoundary⟩
  exact ⟨Q, Qᴴ, H, hasMatrixInverse_of_isUnitaryMatrix hQ, hH, hEq, hBoundary⟩

/-- Subsingleton matrices have the trivial unitary Hessenberg decomposition. -/
theorem base_unitaryHessenberg_subsingleton
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Subsingleton ι]
    (A : Matrix ι ι ℂ) :
    HasUnitaryHessenberg A := by
  refine ⟨1, A, isUnitaryMatrix_one, ?_, ?_⟩
  · exact isUpperHessenberg_subsingleton A
  · simp

/-- Subsingleton matrices with a zero boundary column satisfy the boundary target. -/
theorem base_unitaryHessenbergBoundary_subsingleton_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Subsingleton ι] (A : Matrix ι ι ℂ) :
    HasUnitaryHessenbergBoundary A (0 : Matrix ι Unit ℂ) := by
  refine ⟨1, A, isUnitaryMatrix_one, ?_, ?_, ?_⟩
  · exact isUpperHessenberg_subsingleton A
  · simp
  · intro i hi
    exact False.elim (hi (Subsingleton.elim _ _))

/-- Transport a unitary Hessenberg witness backward across a unitary similarity. -/
theorem unitaryHessenberg_transport_unitarySimilarity
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (Q A B : Matrix ι ι ℂ)
    (hQ : IsUnitaryMatrix Q)
    (hB : B = Qᴴ * A * Q)
    (hHess : HasUnitaryHessenberg B) :
    HasUnitaryHessenberg A := by
  rcases hHess with ⟨S, H, hS, hH, hEq⟩
  refine ⟨Q * S, H, isUnitaryMatrix_mul hQ hS, hH, ?_⟩
  calc
    A = (Q * Qᴴ) * A * (Q * Qᴴ) := by
      simp [hQ.2]
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by
      simp [Matrix.mul_assoc]
    _ = Q * B * Qᴴ := by
      rw [← hB]
    _ = Q * (S * H * Sᴴ) * Qᴴ := by
      rw [hEq]
    _ = (Q * S) * H * (Q * S)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]

end MatDecompFormal.Instances
