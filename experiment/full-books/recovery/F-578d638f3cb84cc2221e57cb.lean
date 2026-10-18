import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_578d638f3cb84cc2221e57cb






                                                                               

noncomputable section

universe u

open scoped RealInnerProductSpace

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                          

                                                                      
                                                                                
                                           
                                                          
                                            
                                                                   

                                                                                                
                                                                                                  
                                                                                                
               

                                                                                                 
                                                                                                 
                                                                                         
                                                                           
                                                                                           
                                                                      

theorem recovered_0
    (g1 : E → EReal) (d w : E) :
    dual_proximal_gradient_primal_x_argmax
      (denoising_problem_objective d g1 id)
      (LinearMap.id : E →ₗ[ℝ] E)
      w =
      prox[g1] (d + w) := by
  first
  | exact _root_.DenoisingPrimal.argmax_eq_prox
  | exact _root_.DenoisingPrimal.argmax_eq_prox (g1 := g1) (d := d) (w := w)
  | solve | apply _root_.DenoisingPrimal.argmax_eq_prox <;> assumption

#print axioms recovered_0

@[simp] theorem recovered_1
    {g1 : E → EReal} {d w u : E} :
    u ∈ dual_proximal_gradient_primal_x_argmax
      (denoising_problem_objective d g1 id)
      (LinearMap.id : E →ₗ[ℝ] E)
      w ↔
      u ∈ prox[g1] (d + w) := by
  first
  | exact _root_.DenoisingPrimal.mem_argmax_iff
  | exact _root_.DenoisingPrimal.mem_argmax_iff (g1 := g1) (d := d) (w := w) (u := u)
  | solve | apply _root_.DenoisingPrimal.mem_argmax_iff <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_578d638f3cb84cc2221e57cb
