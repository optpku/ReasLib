import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_3
import ReasLib.Analysis.Optimization.DescentDirection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_18b94172e13fbba6d4d13492



                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

                                                                           
                                                                                              
                                                                     

                                                                                      
                                                                                  

def recovered_0 (f : E → EReal) (x d : E) : Prop :=
  d ≠ 0 ∧
    ∃ ℓ : EReal,
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
        ℓ < 0

                                                                                        
                                                       
                                                                                                
                                       

example : @recovered_0 = (by first | exact @_root_.is_descent_direction_at | (apply _root_.is_descent_direction_at <;> assumption) | (intros; apply _root_.is_descent_direction_at <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    {f : E → EReal} {x d : E} :
    is_descent_direction_at f x d ↔
      d ≠ 0 ∧
        ∃ ℓ : EReal,
          Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
            ℓ < 0 := by
  first
  | exact _root_.is_descent_direction_at_iff
  | exact _root_.is_descent_direction_at_iff (f := f) (x := x) (d := d)
  | solve | apply _root_.is_descent_direction_at_iff <;> assumption
  | solve | symm; apply _root_.is_descent_direction_at_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_18b94172e13fbba6d4d13492
