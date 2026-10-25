import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import ReasLib.Analysis.Calculus.DirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a30bb2ec43380f045a71fe8c



                                                                               

universe u

open scoped Topology
open Filter

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

                                                                                   
                                                                                         
                                                                                              
                                                                                              
                       

                                                                                              
                                                                

def recovered_0 (f : E → EReal) (x d : E) (ℓ : EReal) : Prop :=
  Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ)

                                                                                                
                                                                
                                                                                             
                               

example : @recovered_0 = (by first | exact @_root_.has_directional_derivative_at | (apply _root_.has_directional_derivative_at <;> assumption) | (intros; apply _root_.has_directional_derivative_at <;> assumption)) := rfl
#print axioms recovered_0

noncomputable def recovered_1 (f : E → EReal) (x d : E) : EReal :=
  limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal))

                                                                                       
                                                                   
                                                                                             
                              

example : @recovered_1 = (by first | exact @_root_.directional_derivative | (apply _root_.directional_derivative <;> assumption) | (intros; apply _root_.directional_derivative <;> assumption)) := rfl
#print axioms recovered_1

theorem recovered_2
    {f : E → EReal} {x d : E} {ℓ : EReal}
    (h : has_directional_derivative_at f x d ℓ) :
    directional_derivative f x d = ℓ := by
  first
  | exact _root_.directional_derivative_eq_of_has_directional_derivative_at
  | exact _root_.directional_derivative_eq_of_has_directional_derivative_at (f := f) (x := x) (d := d) (ℓ := ℓ) (h := h)
  | solve | apply _root_.directional_derivative_eq_of_has_directional_derivative_at <;> assumption
  | solve | symm; apply _root_.directional_derivative_eq_of_has_directional_derivative_at <;> assumption

#print axioms recovered_2
end



end Recovery_F_a30bb2ec43380f045a71fe8c
