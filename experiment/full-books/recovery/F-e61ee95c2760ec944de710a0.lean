import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_22
import ReasLib.Analysis.Order.PositiveOrthant
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e61ee95c2760ec944de710a0



                                                                               

section

variable (n : ℕ)

                                                                                             
                                                       

def recovered_0 : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))

                                                                                     
                                                                                                 

example : @recovered_0 = (by first | exact @_root_.positiveOrthant | (apply _root_.positiveOrthant <;> assumption) | (intros; apply _root_.positiveOrthant <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ ∀ i, 0 < x i := by
  first
  | exact _root_.mem_positiveOrthant_iff
  | exact _root_.mem_positiveOrthant_iff (x := x)
  | solve | apply _root_.mem_positiveOrthant_iff <;> assumption
  | solve | symm; apply _root_.mem_positiveOrthant_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_e61ee95c2760ec944de710a0
