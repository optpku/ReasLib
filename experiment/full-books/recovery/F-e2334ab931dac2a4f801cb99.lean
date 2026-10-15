import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e2334ab931dac2a4f801cb99



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

/- Definition 1.44: the textbook adjoint transformation of a linear map between finite-dimensional
real inner product spaces is the canonical mathlib construction `LinearMap.adjoint`. -/
recall LinearMap.adjoint

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Proof sketch: this is exactly `LinearMap.adjoint_inner_left` with the two sides swapped into the
-- textbook order.
/-  The adjoint transformation satisfies the defining inner-product relation. -/

theorem recovered_0 (A : V →ₗ[ℝ] E) (x : V) (y : E) :
    inner ℝ y (A x) = inner ℝ (A.adjoint y) x := by
  first
  | exact _root_.adjoint_transformation_inner_eq
  | solve | apply _root_.adjoint_transformation_inner_eq <;> assumption

#print axioms recovered_0
end

section

variable {m n : ℕ}

-- Proof sketch: specialize `Matrix.toEuclideanLin_conjTranspose_eq_adjoint` to real matrices and
-- simplify `conjTranspose` to `transpose`.
/-  For a real matrix acting on Euclidean spaces, the adjoint linear map is represented by the
transpose matrix. -/

theorem recovered_1 (A : Matrix (Fin m) (Fin n) ℝ) :
    A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
  first
  | exact _root_.matrix_transpose_toEuclideanLin_eq_adjoint
  | solve | apply _root_.matrix_transpose_toEuclideanLin_eq_adjoint <;> assumption

#print axioms recovered_1
end



end Recovery_F_e2334ab931dac2a4f801cb99
