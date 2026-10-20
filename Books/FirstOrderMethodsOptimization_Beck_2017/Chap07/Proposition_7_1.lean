module

public import ReasLib.Analysis.Matrix.Spectrum

-- Declarations for this item will be appended below by the statement pipeline.

@[expose] public section

open Matrix

noncomputable section

section

variable {n : ℕ}

/- A real symmetric matrix is Hermitian. -/
#check (Matrix.IsSymm.isHermitian_of_real :
  ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X.IsSymm → X.IsHermitian)

/- Proposition 7.1: every real symmetric matrix admits an orthogonal diagonalization whose
diagonal entries are the eigenvalues of the matrix. -/
#check (symmetric_matrix_exists_orthogonal_diagonalization :
  ∀ (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm),
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      X = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (hX.isHermitian_of_real.eigenvalues) *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)

end
