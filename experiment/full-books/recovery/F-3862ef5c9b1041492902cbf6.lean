import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3862ef5c9b1041492902cbf6



-- Declarations for this item will be appended below by the statement pipeline.

open scoped Matrix

section

variable {m n k : ℕ}

-- Proof sketch: use the canonical owner abstraction `LinearMap.toMatrix` with respect to the
-- standard bases `Matrix.stdBasis` on the domain and `Pi.basisFun` on the codomain. The `r`th row
-- of that matrix gives the coefficients of the representing matrix `A r`; expanding `X` in the
-- standard matrix basis yields the entrywise sum, which is then identified with the trace formula.
/-  Proposition 1.6: every linear map from `ℝ^{m × n}` to `ℝ^k` is given coordinatewise by
Frobenius pairings with a family of matrices. -/

theorem recovered_0
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ A : Fin k → Matrix (Fin m) (Fin n) ℝ,
      ∀ X, 𝒜 X = fun r ↦ Matrix.trace ((A r)ᵀ * X) := by
  first
  | exact _root_.exists_matrix_trace_representation
  | solve | apply _root_.exists_matrix_trace_representation <;> assumption

#print axioms recovered_0
end



end Recovery_F_3862ef5c9b1041492902cbf6
