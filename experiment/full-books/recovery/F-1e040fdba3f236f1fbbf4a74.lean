import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_15
import ReasLib.Analysis.MetricSpace.Fejer
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1e040fdba3f236f1fbbf4a74



                                                                               

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

                                                                                                
                                                                                            
                                                                                              
                                                                                                  
                                           

                                                                                       
                                                                                               
           

def recovered_0 (x : ℕ → α) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y

                                                                                                 
                                                                                               
                                                  
                                                                                                 
                                          

example : @recovered_0 = (by first | exact @_root_.IsFejerMonotoneWithRespectTo | (apply _root_.IsFejerMonotoneWithRespectTo <;> assumption) | (intros; apply _root_.IsFejerMonotoneWithRespectTo <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (x : ℕ → α) (S : Set α) :
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y) := by
  first
  | exact _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist
  | exact _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist (x := x) (S := S)
  | solve | apply _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist <;> assumption
  | solve | symm; apply _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist <;> assumption

#print axioms recovered_1
end



end Recovery_F_1e040fdba3f236f1fbbf4a74
