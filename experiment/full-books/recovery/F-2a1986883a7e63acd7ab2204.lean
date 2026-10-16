import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2a1986883a7e63acd7ab2204



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

noncomputable section

section

variable {m n : ℕ}

/- Definition 7.15 is `source-facing`: the textbook introduces the finite vector of singular
values of a real `m × n` matrix. The `core/canonical` owner in mathlib is
`LinearMap.singularValues` for the Euclidean linear map `X.toEuclideanLin`, and the source-facing
vector is obtained by restricting that ordered sequence to the first `min m n` entries. -/

/-  Definition 7.15: the singular values function sends a real `m × n` matrix to the vector in
`ℝ^(min m n)` whose entries are the singular values of the matrix in weakly decreasing order. -/

noncomputable def recovered_0 (X : Matrix (Fin m) (Fin n) ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ X.toEuclideanLin.singularValues i

-- Proof sketch: unfold `singular_value_function`; evaluation at `i` is definitionally the `i`-th
-- entry of the ordered singular-value sequence of the Euclidean linear map associated to `X`.
/-  Evaluating `singular_value_function X` at `i` returns the `i`-th singular value of the
Euclidean linear map associated to `X`. -/

example : @recovered_0 = @_root_.singular_value_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    singular_value_function X i = X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.singular_value_function_apply
  | solve | apply _root_.singular_value_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singular_value_function X) := by
  first
  | exact _root_.singular_value_function_antitone
  | solve | apply _root_.singular_value_function_antitone <;> assumption

#print axioms recovered_2

theorem recovered_3 (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    0 ≤ singular_value_function X i := by
  first
  | exact _root_.singular_value_function_nonneg
  | solve | apply _root_.singular_value_function_nonneg <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_2a1986883a7e63acd7ab2204
