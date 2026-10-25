import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_5_feasible_set
import Mathlib.Data.Real.Basic
import ReasLib.Analysis.Optimization.FeasibleSet
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_de96edb8ebb54ed6f78072b5



                                                                               

universe u

section

variable {E : Type u} {m : ℕ}

                                                                                               
                                                                                               
                                                         

                                                                                        

def recovered_0 (g : Fin m → E → ℝ) : Set E :=
  {x | ∀ i, g i x ≤ 0}


example : @recovered_0 = (by first | exact @_root_.inequality_feasible_set | (apply _root_.inequality_feasible_set <;> assumption) | (intros; apply _root_.inequality_feasible_set <;> assumption)) := rfl
#print axioms recovered_0
variable {g : Fin m → E → ℝ}

                                                                                          
               

@[simp] theorem recovered_1 {x : E} :
    x ∈ inequality_feasible_set g ↔ ∀ i, g i x ≤ 0 := by
  first
  | exact _root_.mem_inequality_feasible_set
  | exact _root_.mem_inequality_feasible_set (x := x)
  | solve | apply _root_.mem_inequality_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_inequality_feasible_set <;> assumption

#print axioms recovered_1
end



end Recovery_F_de96edb8ebb54ed6f78072b5
