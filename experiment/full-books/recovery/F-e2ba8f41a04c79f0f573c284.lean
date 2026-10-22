import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Data.EReal.Operations
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e2ba8f41a04c79f0f573c284








                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                         
                                                                                                 
                                                                               
                                                                                             
                                                                                             
                        
                                                                                              
                                                                                                
                                                                                       
                                                                                           
                                           

recall IsProperExtendedRealFunction
recall is_convex_function
recall subdifferential
recall conjugate_function

                                                                                       
                                                                              

lemma recovered_0
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hy : y ∈ ∂f(x)) (z : E) :
    ((y z : EReal) - f z) ≤ (y x : EReal) - f x := by
  first
  | exact _root_.conjugateObjective_le_pairingSub_of_memSubdifferential
  | exact _root_.conjugateObjective_le_pairingSub_of_memSubdifferential (f := f) (hf_ne_bot := hf_ne_bot) (x := x) (y := y) (hy := hy) (z := z)
  | solve | apply _root_.conjugateObjective_le_pairingSub_of_memSubdifferential <;> assumption
  | solve | symm; apply _root_.conjugateObjective_le_pairingSub_of_memSubdifferential <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hx : x ∈ effective_domain f) (hle : conjugate_function f y ≤ (y x : EReal) - f x) :
    y ∈ ∂ f(x) := by
  first
  | exact _root_.mem_subdifferential_of_conjugate_le_pairingSub
  | exact _root_.mem_subdifferential_of_conjugate_le_pairingSub (f := f) (hf_ne_bot := hf_ne_bot) (x := x) (y := y) (hx := hx) (hle := hle)
  | solve | apply _root_.mem_subdifferential_of_conjugate_le_pairingSub <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_of_conjugate_le_pairingSub <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) (x : E) (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  first
  | exact _root_.pairing_eq_add_conjugate_iff_mem_subdifferential
  | exact _root_.pairing_eq_add_conjugate_iff_mem_subdifferential (f := f) (hf_ne_bot := hf_ne_bot) (x := x) (y := y)
  | solve | apply _root_.pairing_eq_add_conjugate_iff_mem_subdifferential <;> assumption
  | solve | symm; apply _root_.pairing_eq_add_conjugate_iff_mem_subdifferential <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  first
  | exact _root_.pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
  | exact _root_.pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper (f := f) (hf_proper := hf_proper) (x := x) (y := y)
  | solve | apply _root_.pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper <;> assumption
  | solve | symm; apply _root_.pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                 

lemma recovered_4
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  first
  | exact _root_.conjugateFunctionNeBot_ofProper
  | exact _root_.conjugateFunctionNeBot_ofProper (f := f) (hf_proper := hf_proper) (y := y)
  | solve | apply _root_.conjugateFunctionNeBot_ofProper <;> assumption
  | solve | symm; apply _root_.conjugateFunctionNeBot_ofProper <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                          
                                                     

lemma recovered_5
    {a b c : EReal} (ha_ne_bot : a ≠ ⊥) (hb_ne_bot : b ≠ ⊥) (hc_ne_top : c ≠ ⊤) :
    c = a + b ↔ a = c - b := by
  first
  | exact _root_.eq_add_iff_left_eq_sub_of_ne_bot
  | exact _root_.eq_add_iff_left_eq_sub_of_ne_bot (a := a) (b := b) (c := c) (ha_ne_bot := ha_ne_bot) (hb_ne_bot := hb_ne_bot) (hc_ne_top := hc_ne_top)
  | solve | apply _root_.eq_add_iff_left_eq_sub_of_ne_bot <;> assumption
  | solve | symm; apply _root_.eq_add_iff_left_eq_sub_of_ne_bot <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    f x = (y x : EReal) - conjugate_function f y ↔
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
        (y x : EReal) - conjugate_function f y := by
  first
  | exact _root_.primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
  | exact _root_.primalSub_eq_biconjugateSub_iff_of_proper_closedConvex (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (y := y)
  | solve | apply _root_.primalSub_eq_biconjugateSub_iff_of_proper_closedConvex <;> assumption
  | solve | symm; apply _root_.primalSub_eq_biconjugateSub_iff_of_proper_closedConvex <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (x : E) :
    conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥ := by
  first
  | exact _root_.biconjugateValue_ne_bot_of_proper_convex
  | exact _root_.biconjugateValue_ne_bot_of_proper_convex (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.biconjugateValue_ne_bot_of_proper_convex <;> assumption
  | solve | symm; apply _root_.biconjugateValue_ne_bot_of_proper_convex <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      (y x : EReal) = conjugate_function f y +
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) := by
  first
  | exact _root_.primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex
  | exact _root_.primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (y := y)
  | solve | apply _root_.primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex <;> assumption
  | solve | symm; apply _root_.primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex <;> assumption

#print axioms recovered_8
omit [FiniteDimensional ℝ E] in
                                                                                             
                                                                                         

lemma recovered_9
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = conjugate_function f y +
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  first
  | exact _root_.conjugatePairingEq_iff_eval_mem_subdifferential
  | exact _root_.conjugatePairingEq_iff_eval_mem_subdifferential (f := f) (hf_proper := hf_proper) (x := x) (y := y)
  | solve | apply _root_.conjugatePairingEq_iff_eval_mem_subdifferential <;> assumption
  | solve | symm; apply _root_.conjugatePairingEq_iff_eval_mem_subdifferential <;> assumption

#print axioms recovered_9

theorem recovered_10
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  first
  | exact _root_.pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate
  | exact _root_.pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (y := y)
  | solve | apply _root_.pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate <;> assumption
  | solve | symm; apply _root_.pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate <;> assumption

#print axioms recovered_10
end



end Recovery_F_e2ba8f41a04c79f0f573c284
