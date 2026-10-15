import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_22
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e61ee95c2760ec944de710a0



-- Declarations for this item will be appended below by the statement pipeline.

section

variable (n : ℕ)

/-  Definition 1.22: The positive orthant `ℝ^n_{++}` is the subset of `ℝ^n` consisting of the
vectors whose coordinates are all strictly positive. -/

def recovered_0 : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))

-- Proof sketch: unfold `positiveOrthant` and simplify membership in the product set.
/-  A vector belongs to the positive orthant exactly when each of its coordinates is positive. -/

example : @recovered_0 = @_root_.positiveOrthant := rfl
#print axioms recovered_0

theorem recovered_1 {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ ∀ i, 0 < x i := by
  first
  | exact _root_.mem_positiveOrthant_iff
  | solve | apply _root_.mem_positiveOrthant_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_e61ee95c2760ec944de710a0
