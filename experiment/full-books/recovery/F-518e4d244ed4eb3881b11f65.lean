import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_18
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_518e4d244ed4eb3881b11f65






                                                                               

noncomputable section

universe u

open Metric
open scoped BigOperators

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                            
                                                                  

                                                          
                                                                                                
        
                                                                                                
                           
                                                                                              
                                

                                                                                                 
                                                                                      

namespace DualBlockProximalGradient

                                                                                               
                                                                                                 
         

def recovered_0
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (α R : PosReal) : Prop :=
  ∀ (y yStar : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))
    (_ : ((α : ℝ) : EReal) ≤ q(f, g) y.ofLp)
    (_ : yStar.ofLp ∈ Λ*(f, g)),
    ‖y - yStar‖ ≤ (R : ℝ)


example : @DualBlockProximalGradient.recovered_0 = (by first | exact @_root_.DualBlockProximalGradient.IsSuperlevelRadius | (apply _root_.DualBlockProximalGradient.IsSuperlevelRadius <;> assumption) | (intros; apply _root_.DualBlockProximalGradient.IsSuperlevelRadius <;> assumption)) := rfl
#print axioms DualBlockProximalGradient.recovered_0
end DualBlockProximalGradient

                                                                                                
                                                                                                
                                                                                  
                                         

                                                                          
                                                          

namespace IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem

variable {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}

                                                                                                  
                                                    

theorem recovered_2
    (h : IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem f g σ) (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))
        (_ : ((α : ℝ) : EReal) ≤ q(f, g) y.ofLp),
        infDist y {yStar | yStar.ofLp ∈ Λ*(f, g)} ≤ Rα := by
  first
  | exact _root_.DualBlockProximalGradient.bounded_dual_superlevel_distance_to_optimal_set
  | exact _root_.DualBlockProximalGradient.bounded_dual_superlevel_distance_to_optimal_set (h := h) (α := α)
  | solve | apply _root_.DualBlockProximalGradient.bounded_dual_superlevel_distance_to_optimal_set <;> assumption
  | solve | symm; apply _root_.DualBlockProximalGradient.bounded_dual_superlevel_distance_to_optimal_set <;> assumption

#print axioms IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem.recovered_2
end IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem

end


end


end Recovery_F_518e4d244ed4eb3881b11f65
