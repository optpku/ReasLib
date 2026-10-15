import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_21
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fffa2526eb0cd0d2548cb661



-- Declarations for this item will be appended below by the statement pipeline.

section

variable (n : ℕ)

/- Definition 1.21 (core/canonical): the nonnegative orthant `ℝ^n_+` is the principal upper set
`Set.Ici 0` in the pointwise order on `Fin n → ℝ`. -/
#check (Set.Ici (0 : Fin n → ℝ))

/-  Membership in the nonnegative orthant means that every coordinate is nonnegative. -/

theorem recovered_0 {x : Fin n → ℝ} :
    x ∈ Set.Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  first
  | exact _root_.mem_nonnegativeOrthant_iff
  | solve | apply _root_.mem_nonnegativeOrthant_iff <;> assumption

#print axioms recovered_0
end



end Recovery_F_fffa2526eb0cd0d2548cb661
