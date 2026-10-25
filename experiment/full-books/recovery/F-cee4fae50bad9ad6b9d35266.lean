import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_24
import ReasLib.Analysis.Order.CoordinateBox
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cee4fae50bad9ad6b9d35266



                                                                               

section

variable {ι : Type*}

                                                                                             
                                                                                                
                                                                                                
                                    

                                                                               

def recovered_0 (ℓ u : ι → EReal) : Set (ι → ℝ) :=
  {x | ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}


example : @recovered_0 = (by first | exact @_root_.box | (apply _root_.box <;> assumption) | (intros; apply _root_.box <;> assumption)) := rfl
#print axioms recovered_0

                                                                                         
             
                                                                                          
                                        

@[simp] theorem recovered_1 {ℓ u : ι → EReal} {x : ι → ℝ} :
    x ∈ Box[ℓ,u] ↔ ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i := by
  first
  | exact _root_.mem_box_iff
  | exact _root_.mem_box_iff (ℓ := ℓ) (u := u) (x := x)
  | solve | apply _root_.mem_box_iff <;> assumption
  | solve | symm; apply _root_.mem_box_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 (ℓ u : ι → EReal) : IsClosed (Box[ℓ,u] : Set (ι → ℝ)) := by
  first
  | exact _root_.isClosed_box
  | exact _root_.isClosed_box (ℓ := ℓ) (u := u)
  | solve | apply _root_.isClosed_box <;> assumption
  | solve | symm; apply _root_.isClosed_box <;> assumption

#print axioms recovered_2

theorem recovered_3 (ℓ u : ι → ℝ) :
    Box[(fun i ↦ (ℓ i : EReal)), fun i ↦ (u i : EReal)] = Set.Icc ℓ u := by
  first
  | exact _root_.box_eq_Icc
  | exact _root_.box_eq_Icc (ℓ := ℓ) (u := u)
  | solve | apply _root_.box_eq_Icc <;> assumption
  | solve | symm; apply _root_.box_eq_Icc <;> assumption

#print axioms recovered_3
end



end Recovery_F_cee4fae50bad9ad6b9d35266
