module

public import ReasLib.Analysis.Matrix.Spectrum

@[expose] public section

#check (symmetric_eigenvalue_function : {n : ℕ} → symmetricMatrices n → Fin n → ℝ)

/- Definition 7.10: the `i`-th coordinate of the ordered eigenvalue vector of a real symmetric
matrix is its `i`-th eigenvalue in weakly decreasing order. -/
#check (symmetric_eigenvalue_function_apply :
  ∀ {n : ℕ} (X : symmetricMatrices n) (i : Fin n),
    symmetric_eigenvalue_function X i =
      (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i))

#check (symmetric_eigenvalue_function_antitone :
  ∀ {n : ℕ} (X : symmetricMatrices n), Antitone (symmetric_eigenvalue_function X))
