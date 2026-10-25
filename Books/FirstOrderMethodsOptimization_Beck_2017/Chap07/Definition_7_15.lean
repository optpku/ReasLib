module
public import ReasLib.Analysis.Matrix.SingularValues

@[expose] public section

/- Definition 7.15 is `source-facing`: the textbook introduces the finite vector of singular
values of a real `m × n` matrix. The `core/canonical` owner in mathlib is
`LinearMap.singularValues` for the Euclidean linear map `X.toEuclideanLin`, and the source-facing
vector is obtained by restricting that ordered sequence to the first `min m n` entries. -/

#check (singular_value_function :
  {m n : ℕ} → Matrix (Fin m) (Fin n) ℝ → Fin (min m n) → ℝ)

/- Definition 7.15: evaluating the finite singular-value vector gives the corresponding singular
value of the Euclidean linear map associated to the matrix. -/
#check (singular_value_function_apply :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)),
    singular_value_function X i = X.toEuclideanLin.singularValues i)

#check (singular_value_function_antitone :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ), Antitone (singular_value_function X))

#check (singular_value_function_nonneg :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)),
    0 ≤ singular_value_function X i)
