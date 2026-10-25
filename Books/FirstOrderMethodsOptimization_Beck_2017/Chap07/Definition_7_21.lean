module

public import ReasLib.Analysis.Matrix.KyFan

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator

#check (ky_fan_vector_function : {r : ℕ} → ℕ → (Fin r → ℝ) → ℝ)

/- Definition 7.21: the Ky Fan vector functional is the sum of the `k` largest absolute
coordinates, counted with multiplicity. -/
#check (ky_fan_vector_function_def : ∀ {r : ℕ} (k : ℕ) (x : Fin r → ℝ),
  ky_fan_vector_function k x =
    (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum)

#check (ky_fan_vector_function_of_antitone_nonneg :
  ∀ {r : ℕ} (k : ℕ) (v : Fin r → ℝ), Antitone v → (∀ i, 0 ≤ v i) →
    ky_fan_vector_function k v = ∑ i : Fin r with i.1 < k, v i)

#check (ky_fan_matrix_norm : {m n : ℕ} → ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ)

#check (ky_fan_matrix_norm_def : ∀ {m n : ℕ} (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
  ky_fan_matrix_norm k X =
    Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i)

#check (singular_values_eq_zero_of_min_dim_le :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {i : ℕ}, min m n ≤ i →
    X.toEuclideanLin.singularValues i = 0)

#check (sum_range_singular_values_eq_sum_fin_min :
  ∀ {m n : ℕ} (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
    ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
      ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i)

/-- The operator norm of a positive real finite-dimensional endomorphism is its largest
ordered eigenvalue. -/
theorem positive_operator_norm_eq_top_eigenvalue_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hn : Module.finrank ℝ E = k) (hk : 0 < k)
    (hS : S.IsPositive) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  exact hS.norm_eq_eigenvalues_zero hn hk

/- The canonical owner of `real_operator_norm_eq_first_singular_value`. -/
#check (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero :
  ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F), ‖T.toContinuousLinearMap‖ = T.singularValues 0)

/- The canonical owner of `matrix_l2_op_norm_eq_first_singular_value`, with equality reversed. -/
#check (Matrix.l2_induced_matrix_norm_eq_max_singular_value :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ), ‖X‖ = X.toEuclideanLin.singularValues 0)

#check (ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values :
  ∀ {m n : ℕ} (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
    ky_fan_matrix_norm k X =
      ky_fan_vector_function k (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i))

#check (ky_fan_matrix_norm_one_eq_max_singular_value :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ),
    ky_fan_matrix_norm 1 X = X.toEuclideanLin.singularValues 0)

#check (ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm :
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ), ky_fan_matrix_norm 1 X = ‖X‖)
