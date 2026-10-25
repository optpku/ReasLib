import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import ReasLib.Analysis.Optimization.StationaryPoint
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a55e61d55dbcb175064cb6b8




                                                                               

universe u

open InnerProductSpace (toDual)
open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                                                                 
                                                                                                
                                                                                
                                                                                              
                                                                                              
                                                                                               
                   
recall is_differentiable_at
recall subdifferential

                                                                                             
                                                                                           
                                                                                                
                                                                                               

def recovered_0 (f g : E → EReal) (x : E) : Prop :=
  is_differentiable_at f x ∧
    (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈ subdifferential g x

                                                                                                
                                                                                                

example : @recovered_0 = (by first | exact @_root_.is_stationary_point | (apply _root_.is_stationary_point <;> assumption) | (intros; apply _root_.is_stationary_point <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f g : E → EReal} {x : E} :
    is_stationary_point f g x ↔
      is_differentiable_at f x ∧
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈ subdifferential g x := by
  first
  | exact _root_.is_stationary_point_iff
  | exact _root_.is_stationary_point_iff (f := f) (g := g) (x := x)
  | solve | apply _root_.is_stationary_point_iff <;> assumption
  | solve | symm; apply _root_.is_stationary_point_iff <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_a55e61d55dbcb175064cb6b8
