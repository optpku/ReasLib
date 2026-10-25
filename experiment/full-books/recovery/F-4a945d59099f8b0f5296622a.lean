import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4a945d59099f8b0f5296622a




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                                 
                                                                                           
                                                                            

noncomputable def recovered_0 (C : Set E) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ (y x : EReal)) '' C)

                                                                   

example : @recovered_0 = (by first | exact @_root_.support_function | (apply _root_.support_function <;> assumption) | (intros; apply _root_.support_function <;> assumption)) := rfl
#print axioms recovered_0

                                                                                             
           
@[simp]

lemma recovered_1 (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = sSup ((fun x : E ↦ (y x : EReal)) '' C) := by
  first
  | exact _root_.support_function_apply
  | exact _root_.support_function_apply (C := C) (y := y)
  | solve | apply _root_.support_function_apply <;> assumption
  | solve | symm; apply _root_.support_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 {C : Set E} {x : E} (hx : x ∈ C) (y : Module.Dual ℝ E) :
    (y x : EReal) ≤ support_function C y := by
  first
  | exact _root_.le_support_function_of_mem
  | exact _root_.le_support_function_of_mem (C := C) (x := x) (hx := hx) (y := y)
  | solve | apply _root_.le_support_function_of_mem <;> assumption
  | solve | symm; apply _root_.le_support_function_of_mem <;> assumption

#print axioms recovered_2

theorem recovered_3 (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    ⊥ < support_function C y := by
  first
  | exact _root_.bot_lt_support_function
  | exact _root_.bot_lt_support_function (C := C) (hC := hC) (y := y)
  | solve | apply _root_.bot_lt_support_function <;> assumption
  | solve | symm; apply _root_.bot_lt_support_function <;> assumption

#print axioms recovered_3

theorem recovered_4 (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    support_function C y ≠ ⊥ := by
  first
  | exact _root_.support_function_ne_bot
  | exact _root_.support_function_ne_bot (C := C) (hC := hC) (y := y)
  | solve | apply _root_.support_function_ne_bot <;> assumption
  | solve | symm; apply _root_.support_function_ne_bot <;> assumption

#print axioms recovered_4

theorem recovered_5 (C : Set E) (y : Module.Dual ℝ E) {a : EReal}
    (hmax : IsGreatest ((fun x : E ↦ (y x : EReal)) '' C) a) :
    support_function C y = a := by
  first
  | exact _root_.support_function_eq_of_isGreatest_image
  | exact _root_.support_function_eq_of_isGreatest_image (C := C) (y := y) (a := a) (hmax := hmax)
  | solve | apply _root_.support_function_eq_of_isGreatest_image <;> assumption
  | solve | symm; apply _root_.support_function_eq_of_isGreatest_image <;> assumption

#print axioms recovered_5
end



end Recovery_F_4a945d59099f8b0f5296622a
