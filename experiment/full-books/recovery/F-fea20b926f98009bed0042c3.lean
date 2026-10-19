import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fea20b926f98009bed0042c3







                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                             
                                                                                                
                                                                                  
recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall conjugate_function
recall conjugate_function_apply
recall conjugate_function_ne_bot_of_proper
recall mem_subdifferential
recall exists_subdifferentiable_point_in_effective_domain_of_proper_convex
recall subgradient_eval_le_toReal_sub

omit [FiniteDimensional ℝ E] in
                                                                                              
                                              

lemma recovered_0
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    conjugate_function f g ≤ (g x : EReal) - f x := by
  first
  | exact _root_.conjugate_function_le_pairing_sub_of_mem_subdifferential
  | exact _root_.conjugate_function_le_pairing_sub_of_mem_subdifferential (f := f) (hproper := hproper) (x := x) (g := g) (hg := hg)
  | solve | apply _root_.conjugate_function_le_pairing_sub_of_mem_subdifferential <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                                 
             

lemma recovered_1
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    g ∈ effective_domain (conjugate_function f) := by
  first
  | exact _root_.mem_effective_domain_conjugate_function_of_mem_subdifferential
  | exact _root_.mem_effective_domain_conjugate_function_of_mem_subdifferential (f := f) (hproper := hproper) (x := x) (g := g) (hg := hg)
  | solve | apply _root_.mem_effective_domain_conjugate_function_of_mem_subdifferential <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hconvex : is_convex_function f) :
    IsProperExtendedRealFunction (conjugate_function f) := by
  first
  | exact _root_.isProperExtendedRealFunction_conjugate_function
  | exact _root_.isProperExtendedRealFunction_conjugate_function (f := f) (hproper := hproper) (hconvex := hconvex)
  | solve | apply _root_.isProperExtendedRealFunction_conjugate_function <;> assumption

#print axioms recovered_2

instance recovered_3
    (f : E → EReal) [hproper : IsProperExtendedRealFunction f]
    (hconvex : is_convex_function f) :
    IsProperExtendedRealFunction (conjugate_function f) :=
  isProperExtendedRealFunction_conjugate_function f hproper hconvex


example : @recovered_3 = @_root_.instIsProperExtendedRealFunctionConjugateFunction := rfl
#print axioms recovered_3
end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                               
                              

theorem recovered_4
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  first
  | exact _root_.conjugate_function_ne_bot
  | exact _root_.conjugate_function_ne_bot (f := f) (hproper := hproper) (y := y)
  | solve | apply _root_.conjugate_function_ne_bot <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                             

theorem recovered_5
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hconvex : is_convex_function f) :
    (effective_domain (conjugate_function f)).Nonempty := by
  first
  | exact _root_.conjugate_function_effective_domain_nonempty
  | exact _root_.conjugate_function_effective_domain_nonempty (f := f) (hproper := hproper) (hconvex := hconvex)
  | solve | apply _root_.conjugate_function_effective_domain_nonempty <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_fea20b926f98009bed0042c3
