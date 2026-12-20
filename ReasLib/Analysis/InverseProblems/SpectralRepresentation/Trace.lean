/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

public import ReasLib.Analysis.InverseProblems.SpectralRepresentation.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Symmetry and trace of spectrally represented matrices

An influence matrix with an orthogonal spectral representation is symmetric.
Its trace, the trace of its square, and the Gram traces of influence and
reconstruction matrices are determined by the corresponding diagonal weights.
-/

public section

noncomputable section

open scoped BigOperators Matrix

universe u

section

variable {n : Type u} [Fintype n] [DecidableEq n]

namespace HasInfluenceMatrixSpectralRep

/-- An influence matrix with an orthogonal spectral representation is symmetric. -/
theorem isSymm
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.IsSymm Aα := by
  -- Expand the stored spectral representation and transpose it directly.
  rw [Matrix.IsSymm, hAα.eq_spectralRep]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- The trace of an influence matrix with an orthogonal spectral representation
is the sum of its filter weights `wα (s i ^ 2)`. -/
theorem trace_eq_sum
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace Aα = ∑ i, wα (s i ^ 2) := by
  rw [hAα.eq_spectralRep]
  exact
    Matrix.trace_orthogonal_conj_diagonal (U := U) (fun i ↦ wα (s i ^ 2)) hAα.orthogonal

/-- For an influence matrix with an orthogonal spectral representation, the trace
of its Gram matrix equals the trace of its square. -/
theorem trace_transpose_mul_eq_trace_sq
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace (Aαᵀ * Aα) = Matrix.trace (Aα ^ 2) := by
  have hsymm : Matrix.IsSymm Aα := hAα.isSymm
  -- Symmetry identifies `Aαᵀ` with `Aα`, after which the product is exactly `Aα ^ 2`.
  calc
    Matrix.trace (Aαᵀ * Aα) = Matrix.trace (Aα * Aα) := by
      rw [hsymm.eq]
    _ = Matrix.trace (Aα ^ 2) := by
      rw [pow_two]

/-- The trace of the square of an influence matrix with an orthogonal spectral
representation is the sum of the squared filter weights `(wα (s i ^ 2)) ^ 2`. -/
theorem trace_sq_eq_sum
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2 := by
  -- Normalize the square to the same orthogonal basis with squared diagonal weights.
  rw [hAα.eq_spectralRep, Matrix.sq_orthogonal_conj_diagonal (U := U) (hU := hAα.orthogonal)]
  exact
    Matrix.trace_orthogonal_conj_diagonal (U := U) (fun i ↦ (wα (s i ^ 2)) ^ 2) hAα.orthogonal

end HasInfluenceMatrixSpectralRep

namespace HasReconstructionSpectralRep

/-- For a reconstruction matrix with the filter representation, the trace of its
Gram matrix is the sum of `(wα (s i ^ 2)) ^ 2 / (s i ^ 2)` over the singular values. -/
theorem trace_transpose_mul_eq_sum
    {Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    Matrix.trace (Rαᵀ * Rα) = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2) := by
  rw [hRα.eq_spectralRep,
    Matrix.transpose_mul_self_orthogonal_diagonal (U := U) (V := V)
      (c := fun i ↦ wα (s i ^ 2) / s i) hRα.orthogonalV]
  calc
    Matrix.trace
        (U * Matrix.diagonal (fun i ↦ (wα (s i ^ 2) / s i) ^ 2) * Uᵀ)
        = ∑ i, (wα (s i ^ 2) / s i) ^ 2 := by
            exact
              Matrix.trace_orthogonal_conj_diagonal (U := U)
                (fun i ↦ (wα (s i ^ 2) / s i) ^ 2) hRα.orthogonalU
    _ = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2) := by
          -- Normalize each scalar square quotient to the source expression.
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_pow]

end HasReconstructionSpectralRep

end
