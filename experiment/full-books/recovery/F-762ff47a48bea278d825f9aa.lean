import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_12
import ReasLib.InformationTheory.Sparsity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_762ff47a48bea278d825f9aa



                                                                               

section

variable {ι : Type*}
variable {α : Type*} [Zero α]

  
                                                                            

                
                                                                                                  
                         
                                                                                                
                                                              
                                                                                                 
                                                                                                 
                          
                                                                                             
                                                                          
                                                                                         
                                                                                              

               
                                                                  
                                                                        

             
                                                          
                                                                 
                                                                                                
                                                                         

                                                                                               
                                                                                         

                                                                                         
                                                                                     
                                                                                                
                                                                                                    

def recovered_0 (s : ℕ) : Set (ι → α) :=
  {x | (Function.support x).encard ≤ s}


example : @recovered_0 = @_root_.sSparseVectors := rfl
#print axioms recovered_0

                                                                                               
                                                                    
                                                                                     
@[simp]

theorem recovered_1 (s : ℕ) (x : ι → α) :
    x ∈ C_[s] ↔ (Function.support x).encard ≤ s := by
  first
  | exact _root_.mem_sSparseVectors_iff
  | exact _root_.mem_sSparseVectors_iff (s := s) (x := x)
  | solve | apply _root_.mem_sSparseVectors_iff <;> assumption

#print axioms recovered_1
section Finite

variable [Fintype ι] [DecidableEq α]

                                                                                    
                                                                                         
                                                                                              

theorem recovered_2 (x : ι → α) :
    (Function.support x).encard = hammingNorm x := by
  first
  | exact _root_.support_encard_eq_hammingNorm
  | exact _root_.support_encard_eq_hammingNorm (x := x)
  | solve | apply _root_.support_encard_eq_hammingNorm <;> assumption

#print axioms recovered_2

theorem recovered_3 (s : ℕ) (x : ι → α) :
    x ∈ C_[s] ↔ hammingNorm x ≤ s := by
  first
  | exact _root_.mem_sSparseVectors_iff_hammingNorm_le
  | exact _root_.mem_sSparseVectors_iff_hammingNorm_le (s := s) (x := x)
  | solve | apply _root_.mem_sSparseVectors_iff_hammingNorm_le <;> assumption

#print axioms recovered_3
end Finite

end



end Recovery_F_762ff47a48bea278d825f9aa
