import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_5_feasible_set
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Optimization.FeasibleSet
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_99dc8c34f5b938f707b6af3a




                                                                               

noncomputable section

section

variable {n p : ℕ}

                                                                                              
                                                                                                
              

                                                                                    
                                                                                              
              
                                                                                                
                                           

                                                                      
                                                                                                
                                                                                                
                                

                                                                                            
                                      

def recovered_0
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  inequality_feasible_set (fun i x ↦ A.toEuclideanLin x i - b i)

                                                                                               
                            

example : @recovered_0 = (by first | exact @_root_.polyhedral_projection_feasible_set | (apply _root_.polyhedral_projection_feasible_set <;> assumption) | (intros; apply _root_.polyhedral_projection_feasible_set <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedral_projection_feasible_set A b ↔
      ∀ i : Fin p, A.toEuclideanLin x i ≤ b i := by
  first
  | exact _root_.mem_polyhedral_projection_feasible_set
  | exact _root_.mem_polyhedral_projection_feasible_set (A := A) (b := b) (x := x)
  | solve | apply _root_.mem_polyhedral_projection_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_polyhedral_projection_feasible_set <;> assumption

#print axioms recovered_1

theorem recovered_2
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_feasible_set A b =
      {x | ∀ i : Fin p, A.toEuclideanLin x i ≤ b i} := by
  first
  | exact _root_.polyhedral_projection_feasible_set_eq_setOf
  | exact _root_.polyhedral_projection_feasible_set_eq_setOf (A := A) (b := b)
  | solve | apply _root_.polyhedral_projection_feasible_set_eq_setOf <;> assumption
  | solve | symm; apply _root_.polyhedral_projection_feasible_set_eq_setOf <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_99dc8c34f5b938f707b6af3a
