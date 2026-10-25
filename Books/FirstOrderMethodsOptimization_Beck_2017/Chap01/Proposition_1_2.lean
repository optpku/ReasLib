module

public import ReasLib.Analysis.Matrix.SingularValues

@[expose] public section

open scoped Matrix.Norms.L2Operator

-- Original declaration: transpose_mul_self_isHermitian.
#check (Matrix.isHermitian_conjTranspose_mul_self :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), (A.transpose * A).IsHermitian)

-- Original declaration: transpose_mul_self_eigenvalue_function.
#check (Matrix.transpose_mul_self_eigenvalue_function :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Fin n → ℝ)

-- Original declaration: transpose_mul_self_eigenvalue_function_apply.
#check (Matrix.transpose_mul_self_eigenvalue_function_apply :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n),
    Matrix.transpose_mul_self_eigenvalue_function A i =
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i))

-- Original private declaration: positiveOperatorNormEqTopEigenvalueReal.
#check (LinearMap.IsPositive.norm_eq_eigenvalues_zero :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hS : S.IsPositive)
    (hn : Module.finrank ℝ E = k) (hk : 0 < k),
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩)

-- Original private declaration: realOperatorNormEqFirstSingularValue.
#check (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero :
  ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F), ‖T.toContinuousLinearMap‖ = T.singularValues 0)

/- Proposition 1.2: the Euclidean induced operator norm of a real matrix equals its largest
singular value. Original declaration: l2_induced_matrix_norm_eq_max_singular_value. -/
#check (Matrix.l2_induced_matrix_norm_eq_max_singular_value :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), ‖A‖ = A.toEuclideanLin.singularValues 0)

-- Original declaration: sq_singular_value_eq_transpose_mul_self_eigenvalue_function.
#check (Matrix.sq_singular_value_eq_transpose_mul_self_eigenvalue_function :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n),
    A.toEuclideanLin.singularValues i ^ 2 = Matrix.transpose_mul_self_eigenvalue_function A i)

-- Original declaration: max_singular_value_eq_sqrt_max_gram_eigenvalue.
#check (Matrix.max_singular_value_eq_sqrt_max_gram_eigenvalue :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n),
    A.toEuclideanLin.singularValues 0 =
      Real.sqrt (Matrix.transpose_mul_self_eigenvalue_function A ⟨0, hn⟩))

-- Original declaration: l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue.
#check (Matrix.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n),
    ‖A‖ = Real.sqrt (Matrix.transpose_mul_self_eigenvalue_function A ⟨0, hn⟩))
