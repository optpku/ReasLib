import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
import ReasLib.Analysis.Optimization.SoftThresholding
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_91de69bc9372d61e9be1168f



                                                                               

noncomputable section

open SignType

section

variable {α : Type*} [Ring α] [LinearOrder α]

                                                             
                                                        
                                                                                                 
                                                                                     
                                                                                           
                                   

                                                                                
                             

def recovered_0 (lam : α) : α → α :=
  fun y ↦ (|y| - lam)⁺ * sign y

                                                            

example : @recovered_0 = (by first | exact @_root_.soft_thresholding | (apply _root_.soft_thresholding <;> assumption) | (intros; apply _root_.soft_thresholding <;> assumption)) := rfl
#print axioms recovered_0

                                                                                                
                                                             
                                                                                               

@[simp] theorem recovered_1 (lam y : α) :
    𝒯[lam] y = (|y| - lam)⁺ * sign y := by
  first
  | exact _root_.soft_thresholding_apply
  | exact _root_.soft_thresholding_apply (lam := lam) (y := y)
  | solve | apply _root_.soft_thresholding_apply <;> assumption
  | solve | symm; apply _root_.soft_thresholding_apply <;> assumption

#print axioms recovered_1
end

section

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

                                                                                        
                                                                                         
                
                                                                                       
                

theorem recovered_2 {lam : α} (hlam : 0 ≤ lam) (y : α) :
    𝒯[lam] y =
      if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
  first
  | exact _root_.soft_thresholding_eq_piecewise
  | exact _root_.soft_thresholding_eq_piecewise (lam := lam) (hlam := hlam) (y := y)
  | solve | apply _root_.soft_thresholding_eq_piecewise <;> assumption
  | solve | symm; apply _root_.soft_thresholding_eq_piecewise <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_91de69bc9372d61e9be1168f
