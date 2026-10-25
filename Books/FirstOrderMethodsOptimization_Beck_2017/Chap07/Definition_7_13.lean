module

public import ReasLib.Analysis.Matrix.Spectrum

@[expose] public section

open scoped BigOperators Matrix

#check (symmetric_schatten_one_norm : ∀ {n : ℕ}, symmetricMatrices n → ℝ)

/- Definition 7.13: the Schatten `1`-norm of a symmetric matrix is the sum of the absolute
values of its ordered eigenvalues. -/
#check (symmetric_schatten_one_norm_apply :
  ∀ {n : ℕ} (X : symmetricMatrices n),
    symmetric_schatten_one_norm X =
      (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|))

#check (symmetric_schatten_one_norm_apply :
  ∀ {n : ℕ} (X : symmetricMatrices n),
    symmetric_schatten_one_norm X = ∑ i, |X.property.isHermitian.eigenvalues i|)

#check (symmetric_schatten_one_norm_apply :
  ∀ {n : ℕ} (X : symmetricMatrices n),
    ‖X‖ₛ₁ = (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|))

#check (symmetric_schatten_one_norm_nonneg :
  ∀ {n : ℕ} (X : symmetricMatrices n), 0 ≤ ‖X‖ₛ₁)
