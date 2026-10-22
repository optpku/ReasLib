import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.ProxGradientLinearizationDefect
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Calculus.LinearizationDefect
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9714cdf729713ce4c5a0e93a



                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                              
                                                                                                
                                                        

                                        
                                                                                         
                                                                                   

def recovered_0 (f : E → EReal) (x : E)
    (y : interior (effective_domain f)) : EReal :=
  f x - f (y : E) -
    (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal)

                                                                         

example : @recovered_0 = (by first | exact @_root_.prox_gradient_linearization_defect | (apply _root_.prox_gradient_linearization_defect <;> assumption) | (intros; apply _root_.prox_gradient_linearization_defect <;> assumption)) := rfl
#print axioms recovered_0

                                                                          

@[simp] theorem recovered_1
    (f : E → EReal) (x : E) (y : interior (effective_domain f)) :
    ℓ[f, x, y] =
      f x - f (y : E) -
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal) := by
  first
  | exact _root_.prox_gradient_linearization_defect_eq
  | exact _root_.prox_gradient_linearization_defect_eq (f := f) (x := x) (y := y)
  | solve | apply _root_.prox_gradient_linearization_defect_eq <;> assumption
  | solve | symm; apply _root_.prox_gradient_linearization_defect_eq <;> assumption

#print axioms recovered_1
end

end



end Recovery_F_9714cdf729713ce4c5a0e93a
