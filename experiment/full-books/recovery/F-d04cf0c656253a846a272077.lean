import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.DualConstraintVector
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d04cf0c656253a846a272077



open WithLp (toLp)

universe u

section

variable {E : Type u} {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/-  The coordinatewise constraint family `g i x` viewed as the Euclidean constraint vector used
by the Chapter 8 Lagrangian dual objective. -/

def recovered_0 (g : Fin m → E → ℝ) : E → Λ :=
  fun x ↦ toLp 2 (fun i ↦ g i x)

/-  Evaluating `dual_constraint_vector g x` at coordinate `i` returns `g i x`. -/

example : @recovered_0 = @_root_.dual_constraint_vector := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_constraint_vector g x i = g i x := by
  first
  | exact _root_.dual_constraint_vector_apply
  | solve | apply _root_.dual_constraint_vector_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_d04cf0c656253a846a272077
