import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c4f7e8dcfcab34bcfb7bc047



-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}

/-  Definition 7.12: the spectahedron `γ[n]` is the set of positive semidefinite real `n × n`
matrices with trace equal to `1`. -/

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef ∩ {X | Matrix.trace X = 1}


-- Proof sketch: unfold `spectahedron`, identify membership in `Matrix.PosSemidef` with the
-- positive-semidefinite condition, and simplify membership in the trace-one slice.
/-  Membership in the spectahedron means positive semidefiniteness together with unit trace. -/

example : @recovered_0 = @_root_.spectahedron := rfl
#print axioms recovered_0

theorem recovered_1 (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ γ[n] ↔ X.PosSemidef ∧ Matrix.trace X = 1 := by
  first
  | exact _root_.mem_spectahedron_iff
  | solve | apply _root_.mem_spectahedron_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_c4f7e8dcfcab34bcfb7bc047
