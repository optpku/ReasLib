import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4a945d59099f8b0f5296622a




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Definition 2.9: the support function of a set `C ⊆ E` is the extended-real-valued function on
the dual space `E* = Module.Dual ℝ E` sending `y` to the supremum of the pairings `y x` for
`x ∈ C`. For nonempty `C`, this realizes the textbook codomain `(-∞, ∞]`. -/

noncomputable def recovered_0 (C : Set E) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ (y x : EReal)) '' C)

/-  Textbook notation for the dual-space support function `σ_C`. -/

/-  Evaluating the support function at `y` gives the supremum of the dual pairings `y x` over
`x ∈ C`. -/
@[simp]

example : @recovered_0 = @_root_.support_function := rfl
#print axioms recovered_0

lemma recovered_1 (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = sSup ((fun x : E ↦ (y x : EReal)) '' C) := by
  first
  | exact _root_.support_function_apply
  | solve | apply _root_.support_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 {C : Set E} {x : E} (hx : x ∈ C) (y : Module.Dual ℝ E) :
    (y x : EReal) ≤ support_function C y := by
  first
  | exact _root_.le_support_function_of_mem
  | solve | apply _root_.le_support_function_of_mem <;> assumption

#print axioms recovered_2

theorem recovered_3 (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    ⊥ < support_function C y := by
  first
  | exact _root_.bot_lt_support_function
  | solve | apply _root_.bot_lt_support_function <;> assumption

#print axioms recovered_3

theorem recovered_4 (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    support_function C y ≠ ⊥ := by
  first
  | exact _root_.support_function_ne_bot
  | solve | apply _root_.support_function_ne_bot <;> assumption

#print axioms recovered_4

theorem recovered_5 (C : Set E) (y : Module.Dual ℝ E) {a : EReal}
    (hmax : IsGreatest ((fun x : E ↦ (y x : EReal)) '' C) a) :
    support_function C y = a := by
  first
  | exact _root_.support_function_eq_of_isGreatest_image
  | solve | apply _root_.support_function_eq_of_isGreatest_image <;> assumption

#print axioms recovered_5
end



end Recovery_F_4a945d59099f8b0f5296622a
