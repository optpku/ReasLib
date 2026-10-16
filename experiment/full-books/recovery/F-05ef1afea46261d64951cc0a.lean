import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_05ef1afea46261d64951cc0a



-- Declarations for this item will be appended below by the statement pipeline.

namespace Matrix

/-  Definition 7.17: a real `m × n` matrix is generalized diagonal if every entry outside the
main diagonal vanishes. -/

def recovered_0 {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → X i j = 0

-- Proof sketch: when the matrix is square, `Matrix.IsDiag` is defined by the same off-diagonal
-- vanishing condition. For `Fin n` indices, `i ≠ j` is equivalent to `(i : ℕ) ≠ (j : ℕ)`.
/-  A square real matrix is generalized diagonal exactly when it is diagonal in the standard
mathlib sense. -/

example : @Matrix.recovered_0 = @_root_.Matrix.IsGeneralizedDiag := rfl
#print axioms Matrix.recovered_0

theorem recovered_1 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.IsGeneralizedDiag ↔ X.IsDiag := by
  first
  | exact _root_.Matrix.isGeneralizedDiag_iff_isDiag
  | solve | apply _root_.Matrix.isGeneralizedDiag_iff_isDiag <;> assumption

#print axioms Matrix.recovered_1
end Matrix



end Recovery_F_05ef1afea46261d64951cc0a
