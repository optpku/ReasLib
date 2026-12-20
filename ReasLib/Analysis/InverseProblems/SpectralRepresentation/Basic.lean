/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal spectral representations of influence and reconstruction matrices

Influence and reconstruction matrices carry filter weights in orthogonal
coordinates. These predicates record the matrix equations and the
orthogonality hypotheses, together with the zero-filter condition for
reconstruction.
-/

public section

noncomputable section

open scoped Matrix

universe u

section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- An influence matrix `A` has this spectral representation when `U` is orthogonal
and diagonalizes `A` with weights `w (s i ^ 2)`. -/
structure HasInfluenceMatrixSpectralRep
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) : Prop where
  orthogonal : U ∈ Matrix.orthogonalGroup n ℝ
  eq_spectralRep : A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ

namespace HasInfluenceMatrixSpectralRep

set_option linter.defProp false in
/-- Certify the influence matrix representation from orthogonality of `U` and
the diagonalization of `A` with weights `w (s i ^ 2)`. -/
def ofOrthogonalEq
    {U A : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hA : A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ) :
    HasInfluenceMatrixSpectralRep A U w s :=
  ⟨hU, hA⟩

/-- The influence matrix representation is equivalent to orthogonality of `U`
and the weighted diagonalization of `A`. -/
theorem iff
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) :
    HasInfluenceMatrixSpectralRep A U w s ↔
      U ∈ Matrix.orthogonalGroup n ℝ ∧
        A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ := by
  constructor
  · intro h
    exact ⟨h.orthogonal, h.eq_spectralRep⟩
  · rintro ⟨hU, hA⟩
    exact ofOrthogonalEq hU hA

end HasInfluenceMatrixSpectralRep

/-- A reconstruction matrix `R` has this filter representation when `w 0 = 0`,
`U` and `V` are orthogonal, and `R = V * diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ`. -/
structure HasReconstructionSpectralRep
    (R U V : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) : Prop where
  filter_zero : w 0 = 0
  orthogonalU : U ∈ Matrix.orthogonalGroup n ℝ
  orthogonalV : V ∈ Matrix.orthogonalGroup n ℝ
  eq_spectralRep : R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ

namespace HasReconstructionSpectralRep

set_option linter.defProp false in
/-- Certify the reconstruction matrix representation from `w 0 = 0`, orthogonality
of `U` and `V`, and the matrix formula with weights `w (s i ^ 2) / s i`. -/
def ofOrthogonalEq
    {w : ℝ → ℝ} {U V R : Matrix n n ℝ} {s : n → ℝ}
    (hw0 : w 0 = 0)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hR : R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ) :
    HasReconstructionSpectralRep R U V w s :=
  ⟨hw0, hU, hV, hR⟩

/-- The reconstruction matrix representation is equivalent to `w 0 = 0`,
orthogonality of both factors, and the weighted matrix formula for `R`. -/
theorem iff
    (R U V : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) :
    HasReconstructionSpectralRep R U V w s ↔
      w 0 = 0 ∧
        U ∈ Matrix.orthogonalGroup n ℝ ∧
          V ∈ Matrix.orthogonalGroup n ℝ ∧
            R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ := by
  constructor
  · intro h
    exact ⟨h.filter_zero, h.orthogonalU, h.orthogonalV, h.eq_spectralRep⟩
  · rintro ⟨hw0, hU, hV, hR⟩
    exact ofOrthogonalEq hw0 hU hV hR

end HasReconstructionSpectralRep

end
