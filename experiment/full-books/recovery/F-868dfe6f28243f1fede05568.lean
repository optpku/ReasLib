import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Remark_10_35
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_868dfe6f28243f1fede05568


section

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/-  The explicit affine comparison sequence `k ↦ ((k : ℝ) + 2) / 2` used in the FISTA rate
argument. -/

def recovered_0 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / 2

/-  The explicit formula for `fista_affine_comparison`. -/

example : @recovered_0 = @_root_.fista_affine_comparison := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (k : ℕ) :
    fista_affine_comparison k = ((k : ℝ) + 2) / 2 := by
  first
  | exact _root_.fista_affine_comparison_apply
  | exact _root_.fista_affine_comparison_apply (k := k)
  | solve | apply _root_.fista_affine_comparison_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ fista_affine_comparison k := by
  first
  | exact _root_.fista_affine_comparison_lower_bound
  | exact _root_.fista_affine_comparison_lower_bound (k := k)
  | solve | apply _root_.fista_affine_comparison_lower_bound <;> assumption

#print axioms recovered_2

theorem recovered_3 (k : ℕ) :
    fista_affine_comparison (k + 1) ^ (2 : ℕ) - fista_affine_comparison (k + 1) ≤
      fista_affine_comparison k ^ (2 : ℕ) := by
  first
  | exact _root_.fista_affine_comparison_quadratic_recursion_bound
  | exact _root_.fista_affine_comparison_quadratic_recursion_bound (k := k)
  | solve | apply _root_.fista_affine_comparison_quadratic_recursion_bound <;> assumption

#print axioms recovered_3


end

end


end Recovery_F_868dfe6f28243f1fede05568
