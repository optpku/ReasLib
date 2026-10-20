module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_34
public import ReasLib.Analysis.Matrix.OperatorNorm

open scoped Matrix

#check (Matrix.maxAbsColumnSum :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → ℝ)

#check (Matrix.maxAbsColumnSum_eq_sup :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.maxAbsColumnSum A =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊ : NNReal))

#check (Matrix.induced_l1_opNNNorm_eq_max_column_sum :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊))

/- Proposition 1.3: The induced ℓ¹ matrix norm is the maximum absolute column sum. -/
#check (Matrix.induced_l1_norm_eq_max_column_sum :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖[1,1] = Matrix.maxAbsColumnSum A)
