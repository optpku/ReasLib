module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Matrix

/-- Multiplication by a matrix over a field is injective on column vectors exactly when
the matrix has full column rank. -/
theorem mulVec_injective_iff_rank_eq_card {K ι κ : Type*} [Field K] [Fintype κ]
    (A : Matrix ι κ K) : Function.Injective A.mulVec ↔ A.rank = Fintype.card κ := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols]
  exact eq_comm

end Matrix

universe u v w

variable {K : Type u} {n : Type v} [Field K] [Fintype n]

/-- The dimension of the solution space of `A *ᵥ x = 0` is the number of
columns of `A` minus its rank. -/
theorem finrank_matrix_kernel_eq_card_sub_rank
    {m : Type w} (A : Matrix m n K) :
    Module.finrank K A.mulVecLin.ker = Fintype.card n - A.rank := by
  have h : A.rank + Module.finrank K A.mulVecLin.ker = Fintype.card n := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  omega

/-- For a matrix with columns indexed by `Fin n`, the dimension of the solution
space of `A *ᵥ x = 0` is `n` minus the rank of the matrix. -/
theorem finrank_matrix_kernel_eq_ambient_sub_rank
    {m : Type*} {n : ℕ} (A : Matrix m (Fin n) K) :
    Module.finrank K A.mulVecLin.ker = n - A.rank := by
  simpa only [Fintype.card_fin] using finrank_matrix_kernel_eq_card_sub_rank A

open scoped Matrix

/-- If a real submodule is the set of solutions to the homogeneous equation `A *ᵥ x = 0`,
its dimension is the number of columns of `A` minus the rank of `A`. -/
theorem Submodule.finrank_of_eq_mulVec_zero_set
    {m n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (hL : (L : Set (Fin n → ℝ)) = {x : Fin n → ℝ | A *ᵥ x = 0}) :
    Module.finrank ℝ L = n - A.rank := by
  have hker : L = LinearMap.ker A.mulVecLin := by
    ext x
    change x ∈ (L : Set (Fin n → ℝ)) ↔ A.mulVecLin x = 0
    rw [hL]
    simp only [Set.mem_setOf_eq, Matrix.mulVecLin_apply]
  rw [hker]
  simpa using finrank_matrix_kernel_eq_ambient_sub_rank A
