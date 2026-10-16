import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_836bffbb9e2d317d1b57ffd7



-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Matrix
open Matrix

noncomputable section

section

variable {n : ℕ}

/- Definition 1.30: the textbook notation `𝕊^n` is the canonical self-adjoint submodule of real
`n × n` matrices. This abbreviation is the stable owner vocabulary reused throughout the chapter
for the symmetric-matrix space. -/

abbrev recovered_0 (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/- Definition 1.30: `𝕊^n` is the real vector subspace of `n × n` matrices consisting of the
symmetric matrices. This is the canonical self-adjoint submodule of the real matrix star module. -/
#check (symmetricMatrices n : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

-- Proof sketch: membership in the canonical self-adjoint submodule is `star A = A`; for real
-- matrices, `star` is conjugate transpose, which is just transpose.
/-  A real `n × n` matrix belongs to `𝕊^n` exactly when it is equal to its transpose. -/

example : @recovered_0 = @_root_.symmetricMatrices := rfl
#print axioms recovered_0

theorem recovered_1 {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ symmetricMatrices n ↔ Aᵀ = A := by
  first
  | exact _root_.mem_symmetricMatrices_iff
  | exact _root_.mem_symmetricMatrices_iff (A := A)
  | solve | apply _root_.mem_symmetricMatrices_iff <;> assumption

#print axioms recovered_1

theorem recovered_2
    (A B : symmetricMatrices n) :
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j := by
  first
  | exact _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices
  | exact _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices (A := A) (B := B)
  | solve | apply _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_836bffbb9e2d317d1b57ffd7
