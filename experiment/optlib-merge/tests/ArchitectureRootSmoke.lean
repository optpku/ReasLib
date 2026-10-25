import ReasLib

open scoped Matrix.Norms.Frobenius Matrix

example {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ A B = Matrix.trace (Bᵀ * A) := Matrix.inner_eq_trace_transpose_mul A B

example (A B : Matrix (Fin 0) (Fin 0) ℝ) :
    Matrix.trace (Aᵀ * B) = 0 := by simp [Matrix.trace]

#check @HasKLAt
#check @IsCompact.exists_uniform_kl_inequality
#check @spectahedron
#check @symmetricRankOneDualPairing_sub_eq
