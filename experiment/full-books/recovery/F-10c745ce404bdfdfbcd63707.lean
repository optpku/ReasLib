import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
import ReasLib.Analysis.Optimization.SoftThresholding
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_10c745ce404bdfdfbcd63707



                                                                               

noncomputable section

universe u v

                                                                                                  
                                                                                         
                                                                                               
                                                                                               
                                                                                             

                                               
                                                                             
                                                   

                                                                                        
                                                                                            
                                                                                           
                                               

section

variable {ι : Type u}
variable {α : Type v} [Ring α] [LinearOrder α]

local notation "E" => PiLp 2 (fun _ : ι ↦ α)

                                                                                                 
                                                                                    
                                                                          

def recovered_0 (lam : α) : E → E :=
  WithLp.map 2 <| Pi.map fun _ ↦ 𝒯[lam]



example : @recovered_0 = (by first | exact @_root_.softThreshold | (apply _root_.softThreshold <;> assumption) | (intros; apply _root_.softThreshold <;> assumption)) := rfl
#print axioms recovered_0
open scoped SoftThreshold

                                                                     
                                                                                      
                                                                                   

@[simp] theorem recovered_1 (lam : α) (x : E) (i : ι) :
    T_[lam] x i = 𝒯[lam] (x i) := by
  first
  | exact _root_.softThreshold_apply
  | exact _root_.softThreshold_apply (lam := lam) (x := x) (i := i)
  | solve | apply _root_.softThreshold_apply <;> assumption
  | solve | symm; apply _root_.softThreshold_apply <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_10c745ce404bdfdfbcd63707
