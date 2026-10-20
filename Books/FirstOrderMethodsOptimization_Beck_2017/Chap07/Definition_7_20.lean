module

public import ReasLib.Analysis.Matrix.Schatten

public section

open Matrix WithLp
open scoped BigOperators Matrix

variable {m n : ℕ}

#check (matrix_schatten_norm :
  (p : ENNReal) → [Fact (1 ≤ p)] → Matrix (Fin m) (Fin n) ℝ → ℝ)

/- Definition 7.20: the matrix Schatten `p`-norm is the `WithLp p` norm of its finite
singular-value vector. -/
#check (matrix_schatten_norm_def :
  ∀ (p : ENNReal) [Fact (1 ≤ p)] (X : Matrix (Fin m) (Fin n) ℝ),
    matrix_schatten_norm p X =
      ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖)

#check (matrix_schatten_norm_nonneg :
  ∀ (p : ENNReal) [Fact (1 ≤ p)] (X : Matrix (Fin m) (Fin n) ℝ),
    0 ≤ matrix_schatten_norm p X)

#check (matrix_schatten_one_norm_eq_sum_singular_values :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ),
    S_[(1 : ENNReal)] X = ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i)

#check (linfty_norm_eq_first_of_antitone_nonneg :
  ∀ {k : ℕ} (hk : 0 < k) {f : Fin k → ℝ},
    Antitone f → (∀ i, 0 ≤ f i) → ‖toLp (⊤ : ENNReal) f‖ = f ⟨0, hk⟩)

#check (matrix_schatten_top_norm_eq_first_singular_value :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ),
    S_[⊤] X = X.toEuclideanLin.singularValues 0)

section L2Operator

open scoped Matrix.Norms.L2Operator

#check (matrix_schatten_top_norm_eq_l2_induced_matrix_norm :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ), S_[⊤] X = ‖X‖)

end L2Operator

#check (matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ),
    S_[(2 : ENNReal)] X =
      Real.sqrt (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)))

#check (sum_sq_singular_values_eq_trace_transpose_mul :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ),
    (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X))

#check (matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul :
  ∀ (X : Matrix (Fin m) (Fin n) ℝ),
    S_[(2 : ENNReal)] X = Real.sqrt (Matrix.trace (Xᵀ * X)))

end
