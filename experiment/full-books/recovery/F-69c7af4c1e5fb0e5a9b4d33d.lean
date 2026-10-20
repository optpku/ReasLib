import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_4
import ReasLib.Analysis.Optimization.HardThresholding
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_69c7af4c1e5fb0e5a9b4d33d



                                                                               

section

variable {α : Type*} [AddGroup α] [LinearOrder α]

                                                                                        
                                                                                               
                                                                                                   
                                                                                                  
                                                                                            

                                                                                             
                                                                                  

def recovered_0 (a : α) : α → Set α :=
  fun s ↦
    if |s| < a then
      {0}
    else if a < |s| then
      {s}
    else
      {0, s}


example : @recovered_0 = @_root_.hard_thresholding := rfl
#print axioms recovered_0
end


section

variable {α : Type*} [AddGroup α] [LinearOrder α]

                                                                                       
                                                                                                    

@[simp] theorem recovered_1 (a s : α) :
    𝓗[a] s = if |s| < a then {0} else if a < |s| then {s} else {0, s} := by
  first
  | exact _root_.hard_thresholding_apply
  | exact _root_.hard_thresholding_apply (a := a) (s := s)
  | solve | apply _root_.hard_thresholding_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 {a s : α} (h : |s| < a) :
    𝓗[a] s = {0} := by
  first
  | exact _root_.hard_thresholding_of_abs_lt
  | exact _root_.hard_thresholding_of_abs_lt (a := a) (s := s) (h := h)
  | solve | apply _root_.hard_thresholding_of_abs_lt <;> assumption

#print axioms recovered_2

theorem recovered_3 {a s : α} (h : a < |s|) :
    𝓗[a] s = {s} := by
  first
  | exact _root_.hard_thresholding_of_lt_abs
  | exact _root_.hard_thresholding_of_lt_abs (a := a) (s := s) (h := h)
  | solve | apply _root_.hard_thresholding_of_lt_abs <;> assumption

#print axioms recovered_3

theorem recovered_4 {a s : α} (h : |s| = a) :
    𝓗[a] s = {0, s} := by
  first
  | exact _root_.hard_thresholding_of_abs_eq
  | exact _root_.hard_thresholding_of_abs_eq (a := a) (s := s) (h := h)
  | solve | apply _root_.hard_thresholding_of_abs_eq <;> assumption

#print axioms recovered_4
end



end Recovery_F_69c7af4c1e5fb0e5a9b4d33d
