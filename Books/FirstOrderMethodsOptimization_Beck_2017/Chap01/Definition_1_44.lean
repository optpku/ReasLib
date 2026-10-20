module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 1.44: the textbook adjoint transformation of a linear map between finite-dimensional
real inner product spaces is the canonical mathlib construction `LinearMap.adjoint`. -/
#check (LinearMap.adjoint : (V →ₗ[ℝ] E) ≃ₗ⋆[ℝ] (E →ₗ[ℝ] V))

-- Equality symmetry gives the source relation `inner ℝ y (A x) = inner ℝ (A.adjoint y) x`.
#check (LinearMap.adjoint_inner_left : ∀ (A : V →ₗ[ℝ] E) (x : V) (y : E),
  inner ℝ (A.adjoint y) x = inner ℝ y (A x))

end

section

variable {m n : ℕ}

#check (Matrix.toEuclideanLin_conjTranspose_eq_adjoint : ∀ (A : Matrix (Fin m) (Fin n) ℝ),
  A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint)

-- Proof sketch: specialize `Matrix.toEuclideanLin_conjTranspose_eq_adjoint` to real matrices and
-- simplify `conjTranspose` to `transpose`.
/-- For a real matrix acting on Euclidean spaces, the adjoint linear map is represented by the
transpose matrix. -/
theorem matrix_transpose_toEuclideanLin_eq_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
  simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

end

end
