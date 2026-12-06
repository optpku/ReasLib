/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

public import ReasLib.Analysis.InverseProblems.SpectralRepresentation.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Symmetry and trace identities for influence and reconstruction matrices

The influence representation (7.39) uses filter weights `wα (s i ^ 2)`.
The reconstruction representation (7.36) uses weights `wα (s i ^ 2) / s i`
and requires `wα 0 = 0`. Over the reals the adjoint in the source Gram
trace formulas is the matrix transpose.
-/

public section

noncomputable section

open scoped BigOperators Matrix

universe u

/- vogel | Chap07.Lemma_7_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Lemma_7_5
Lemma 7.5 (1). If the influence matrix `Aα` has the Chapter 7 spectral
representation from `(7.39)`, then `Aα` is symmetric.
-/
#check (@_root_.HasInfluenceMatrixSpectralRep.isSymm :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s),
    Matrix.IsSymm Aα)

/- Lemma 7.5 (2). Under the Chapter 7 spectral representation from `(7.39)`,
the trace of `Aα` is `∑ i, wα (s i ^ 2)`.
-/
#check (@_root_.HasInfluenceMatrixSpectralRep.trace_eq_sum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s),
    Matrix.trace Aα = ∑ i, wα (s i ^ 2))

/- Lemma 7.5 (3). Under the Chapter 7 spectral representation from `(7.39)`,
`trace (Aαᵀ * Aα) = trace (Aα ^ 2)`. Over `ℝ`, this is the source formula
`trace (Aα^* * Aα) = trace (Aα ^ 2)`.
-/
#check (@_root_.HasInfluenceMatrixSpectralRep.trace_transpose_mul_eq_trace_sq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s),
    Matrix.trace (Aαᵀ * Aα) = Matrix.trace (Aα ^ 2))

/- Lemma 7.5 (4). Under the Chapter 7 spectral representation from `(7.39)`,
`trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2`.
-/
#check (@_root_.HasInfluenceMatrixSpectralRep.trace_sq_eq_sum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s),
    Matrix.trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2)

/- Lemma 7.5 (5). If the reconstruction operator `Rα` has the Chapter 7
representation from `(7.36)`, then
`trace (Rαᵀ * Rα) = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2)`. Over `ℝ`, this is the
source formula `trace (Rα^* * Rα) = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2)`.
-/
#check (@_root_.HasReconstructionSpectralRep.trace_transpose_mul_eq_sum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hRα : HasReconstructionSpectralRep Rα U V wα s),
    Matrix.trace (Rαᵀ * Rα) = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2))

/- Helper for Lemma 7.5: the trace of an orthogonal conjugate of a diagonal
matrix is the sum of its diagonal entries.
-/
#check (@_root_.Matrix.trace_orthogonal_conj_diagonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ),
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i, d i)

/- Helper for Lemma 7.5: squaring an orthogonal conjugate of a diagonal matrix
keeps the same orthogonal basis and squares the diagonal entries.
-/
#check (@_root_.Matrix.sq_orthogonal_conj_diagonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ),
    (U * Matrix.diagonal d * Uᵀ) ^ 2 =
      U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ)

/- Helper for Lemma 7.5: the matrix `Rᵀ * R` of a biorthogonal diagonal
factorization is an orthogonal conjugate with squared diagonal coefficients.
-/
#check (@_root_.Matrix.transpose_mul_self_orthogonal_diagonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (c : n → ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ),
    (V * Matrix.diagonal c * Uᵀ)ᵀ * (V * Matrix.diagonal c * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ c i ^ 2) * Uᵀ)

section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Helper for Lemma 7.5: the trace of an orthogonal conjugate of a diagonal
matrix is the sum of its diagonal entries. -/
lemma trace_orthogonalDiagonal_eq_sum
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i, d i :=
  _root_.Matrix.trace_orthogonal_conj_diagonal d hU

/-- Helper for Lemma 7.5: squaring an orthogonal conjugate of a diagonal matrix
keeps the same orthogonal basis and squares the diagonal entries. -/
lemma orthogonalDiagonal_sq_eq
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    (U * Matrix.diagonal d * Uᵀ) ^ 2 =
      U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ :=
  _root_.Matrix.sq_orthogonal_conj_diagonal d hU

/-- Lemma 7.5 (1). If the influence matrix `Aα` has the Chapter 7 spectral
representation from `(7.39)`, then `Aα` is symmetric. -/
theorem influenceMatrix_isSymm_of_spectralRep
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.IsSymm Aα :=
  _root_.HasInfluenceMatrixSpectralRep.isSymm hAα

/-- Lemma 7.5 (2). Under the Chapter 7 spectral representation from `(7.39)`,
the trace of `Aα` is `∑ i, wα (s i ^ 2)`. -/
theorem influenceMatrix_trace_of_spectralRep
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace Aα = ∑ i, wα (s i ^ 2) :=
  _root_.HasInfluenceMatrixSpectralRep.trace_eq_sum hAα

/-- Lemma 7.5 (4). Under the Chapter 7 spectral representation from `(7.39)`,
`trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2`. -/
theorem influenceMatrix_trace_sq_of_spectralRep
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2 :=
  _root_.HasInfluenceMatrixSpectralRep.trace_sq_eq_sum hAα

end
