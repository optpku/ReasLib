import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_23
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_009fca260da25e61a9c296d7



-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

section

variable (n : ℕ)

/- Definition 1.23: The unit simplex `Δ_n` in `ℝ^n`, modeled as `Fin n → ℝ`, is the standard
simplex `stdSimplex ℝ (Fin n)` consisting of the nonnegative vectors whose coordinates sum to
`1`. -/
#check (stdSimplex ℝ (Fin n) : Set (Fin n → ℝ))

-- Proof sketch: unfold `stdSimplex`; its defining predicate is exactly the conjunction of
-- coordinatewise nonnegativity and the condition that the finite sum of the coordinates is `1`.
/-  Membership in the unit simplex means coordinatewise nonnegativity and coordinate sum `1`. -/

theorem recovered_0 {x : Fin n → ℝ} :
    x ∈ stdSimplex ℝ (Fin n) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  first
  | exact _root_.mem_unitSimplex_iff
  | solve | apply _root_.mem_unitSimplex_iff <;> assumption

#print axioms recovered_0
end



end Recovery_F_009fca260da25e61a9c296d7
