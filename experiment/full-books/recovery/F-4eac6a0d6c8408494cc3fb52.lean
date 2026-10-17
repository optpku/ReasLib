import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4eac6a0d6c8408494cc3fb52



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

noncomputable section

section

/- Example 2.10 is bridge-only: the intrinsic statement is the chapter owner theorem
`support_function_unit_simplex_eq_coordinate_max`, which already identifies the support function
of the unit simplex with the coordinate supremum `⨆ i, (y i : EReal)`. -/
recall support_function_unit_simplex_eq_coordinate_max

variable {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ)

/- For a nonempty finite index type, the coordinate supremum from the owner theorem is the finite
maximum over `Finset.univ`. -/

theorem recovered_0 :
    support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (y i : EReal)) := by
  first
  | exact _root_.support_function_unit_simplex_eq_coordinate_sup'
  | solve | apply _root_.support_function_unit_simplex_eq_coordinate_sup' <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_4eac6a0d6c8408494cc3fb52
