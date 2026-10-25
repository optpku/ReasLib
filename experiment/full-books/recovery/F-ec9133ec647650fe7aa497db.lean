import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Calculus.ERealDifferentiability
import ReasLib.Analysis.Convex.EffectiveDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ec9133ec647650fe7aa497db



                                                                               

universe u

section

variable {E : Type u}

                                                                                             
                                                  

def recovered_0 (f : E → EReal) : Set E :=
  {x | x ∈ effective_domain f ∧ f x ≠ ⊥}

                                                                                                
       

example : @recovered_0 = (by first | exact @_root_.finite_domain | (apply _root_.finite_domain <;> assumption) | (intros; apply _root_.finite_domain <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ x ∈ effective_domain f ∧ f x ≠ ⊥ := by
  first
  | exact _root_.mem_finite_domain
  | exact _root_.mem_finite_domain (f := f) (x := x)
  | solve | apply _root_.mem_finite_domain <;> assumption
  | solve | symm; apply _root_.mem_finite_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → EReal} (h_ne_bot : ∀ x, f x ≠ ⊥) :
    finite_domain f = effective_domain f := by
  first
  | exact _root_.finite_domain_eq_effective_domain
  | exact _root_.finite_domain_eq_effective_domain (f := f) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.finite_domain_eq_effective_domain <;> assumption
  | solve | symm; apply _root_.finite_domain_eq_effective_domain <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                               
                                                                                       
                        

def recovered_3 (f : E → EReal) (x : E) : Prop :=
  x ∈ interior (finite_domain f) ∧
    DifferentiableAt ℝ (fun y ↦ (f y).toReal) x

                                                                                                  
                                                                                           
                                                                                             
                                                               
                                                                                              
                                                                                             

example : @recovered_3 = (by first | exact @_root_.is_differentiable_at | (apply _root_.is_differentiable_at <;> assumption) | (intros; apply _root_.is_differentiable_at <;> assumption)) := rfl
#print axioms recovered_3

theorem recovered_4 {f : E → EReal} {x : E} :
    is_differentiable_at f x ↔
      ∃ g : StrongDual ℝ E,
        x ∈ interior (finite_domain f) ∧
          HasFDerivAt (fun y ↦ (f y).toReal) g x := by
  first
  | exact _root_.is_differentiable_at_iff_exists_hasFDerivAt
  | exact _root_.is_differentiable_at_iff_exists_hasFDerivAt (f := f) (x := x)
  | solve | apply _root_.is_differentiable_at_iff_exists_hasFDerivAt <;> assumption
  | solve | symm; apply _root_.is_differentiable_at_iff_exists_hasFDerivAt <;> assumption

#print axioms recovered_4
end



end Recovery_F_ec9133ec647650fe7aa497db
