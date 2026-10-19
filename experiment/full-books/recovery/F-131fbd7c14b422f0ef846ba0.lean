import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_131fbd7c14b422f0ef846ba0








                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

  
                                                                           

                                                                         
                                                                                           
                     
                                                                                                 
            

                                                                                                 
                        
  

section CoeReal

variable {E : Type u} [NormedAddCommGroup E]

                                                                                                 
                                                                                      
                                                                                            
                        

theorem recovered_0
    (f : E → ℝ) (x : E) :
    x ∈ interior (effective_domain (Function.toEReal f)) := by
  first
  | exact _root_.mem_interior_effective_domain_of_coe_real
  | exact _root_.mem_interior_effective_domain_of_coe_real (f := f) (x := x)
  | solve | apply _root_.mem_interior_effective_domain_of_coe_real <;> assumption

#print axioms recovered_0

def recovered_1
    (f : E → ℝ) (x : E) :
    interior (effective_domain (Function.toEReal f)) :=
  ⟨x, mem_interior_effective_domain_of_coe_real f x⟩


example : @recovered_1 = @_root_.interior_effective_domain_point_of_real := rfl
#print axioms recovered_1
end CoeReal

                                                                                            
                                                                                                
                                                                                 
                                                                                                 
               

theorem recovered_2
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : E) :
    ∃ y : E, proximal_gradient_step f g x L = {y} := by
  first
  | exact _root_.proximal_gradient_step_eq_singleton
  | exact _root_.proximal_gradient_step_eq_singleton (f := f) (g := g) (L := L) (x := x)
  | solve | apply _root_.proximal_gradient_step_eq_singleton <;> assumption

#print axioms recovered_2

def recovered_3 (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal) :
    interior (effective_domain f) → E :=
  fun x ↦
    Classical.choose <|
      proximal_gradient_step_eq_singleton f g L (x : E)

                                                                                        
                                                                                           
                                                                                              
                                 

                                                                                                
                                    
                                                                                       

example : @recovered_3 = @_root_.prox_grad_operator := rfl
#print axioms recovered_3

theorem recovered_4
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : interior (effective_domain f)) :
    proximal_gradient_step f g (x : E) L =
      {T[L, f, g] x} := by
  first
  | exact _root_.prox_grad_operator_eq_singleton
  | exact _root_.prox_grad_operator_eq_singleton (f := f) (g := g) (L := L) (x := x)
  | solve | apply _root_.prox_grad_operator_eq_singleton <;> assumption

#print axioms recovered_4
section CoeReal

variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

                                                                                        
                                                                                       
                                                                                      

                                                                                                
                                                                                           
                     

abbrev recovered_5
    (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal) : E → E :=
  fun x ↦
    T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)


                                                                                                
                                                                        

example : @recovered_5 = @_root_.prox_gradient_operator := rfl
#print axioms recovered_5

@[simp] theorem recovered_6 (L : PosReal) (x : E) :
    T[L; f, g] x = T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x) := by
  first
  | exact _root_.prox_gradient_operator_apply
  | exact _root_.prox_gradient_operator_apply (L := L) (x := x)
  | solve | apply _root_.prox_gradient_operator_apply <;> assumption

#print axioms recovered_6
end CoeReal

end


end


end Recovery_F_131fbd7c14b422f0ef846ba0
