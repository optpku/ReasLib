import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_4
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import ReasLib.Analysis.Optimization.PolytopeQuadratic
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2be8a6adc94ff15ffa396287






                                                                               

open Matrix

noncomputable section

section

variable {n l : ℕ}

local notation "E" => Fin n → ℝ

                                                                                           
                                                                                              
                                          

                                                                             
                              
                                                                                              

                                                                                                 
                                                                                             
                                                                                                 
                                                                                                  
                                                                                                 
                                                                                            
                                                               

                                                                                             
                                                         
recall quadratic_affine_function
recall quadratic_affine_function_apply
recall constrained_problem_objective
recall constrained_problem_objective_of_mem
recall constrained_problem_objective_of_not_mem

                                                                                     

def recovered_0 (a : Fin l → E) : Set E :=
  convexHull ℝ (Set.range a)

                                                                                                
            

example : @recovered_0 = (by first | exact @_root_.polytope_quadratic_feasible_set | (apply _root_.polytope_quadratic_feasible_set <;> assumption) | (intros; apply _root_.polytope_quadratic_feasible_set <;> assumption)) := rfl
#print axioms recovered_0

abbrev recovered_1
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) : E → ℝ :=
  quadratic_affine_function Q b 0

                                                                                             
                                      
                                                                                   
                           

example : @recovered_1 = (by first | exact @_root_.polytope_quadratic_objective | (apply _root_.polytope_quadratic_objective <;> assumption) | (intros; apply _root_.polytope_quadratic_objective <;> assumption)) := rfl
#print axioms recovered_1

@[simp] theorem recovered_2
    (Q : Matrix (Fin n) (Fin n) ℝ) (b x : E) :
    polytope_quadratic_objective Q b x =
      (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct b x := by
  first
  | exact _root_.polytope_quadratic_objective_apply
  | exact _root_.polytope_quadratic_objective_apply (Q := Q) (b := b) (x := x)
  | solve | apply _root_.polytope_quadratic_objective_apply <;> assumption
  | solve | symm; apply _root_.polytope_quadratic_objective_apply <;> assumption

#print axioms recovered_2

abbrev recovered_3
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) : E → EReal :=
  constrained_problem_objective
    (polytope_quadratic_objective Q b).toEReal
    (polytope_quadratic_feasible_set a)

                                                                                               
                                                               
                                          
                                                                                                

example : @recovered_3 = (by first | exact @_root_.polytope_quadratic_problem | (apply _root_.polytope_quadratic_problem <;> assumption) | (intros; apply _root_.polytope_quadratic_problem <;> assumption)) := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) {x : E}
    (hx : x ∈ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = polytope_quadratic_objective Q b x := by
  first
  | exact _root_.polytope_quadratic_problem_of_mem
  | exact _root_.polytope_quadratic_problem_of_mem (Q := Q) (b := b) (a := a) (x := x) (hx := hx)
  | solve | apply _root_.polytope_quadratic_problem_of_mem <;> assumption
  | solve | symm; apply _root_.polytope_quadratic_problem_of_mem <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) {x : E}
    (hx : x ∉ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = ⊤ := by
  first
  | exact _root_.polytope_quadratic_problem_of_not_mem
  | exact _root_.polytope_quadratic_problem_of_not_mem (Q := Q) (b := b) (a := a) (x := x) (hx := hx)
  | solve | apply _root_.polytope_quadratic_problem_of_not_mem <;> assumption
  | solve | symm; apply _root_.polytope_quadratic_problem_of_not_mem <;> assumption

#print axioms recovered_5

def recovered_6
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) : EReal :=
  sInf (Set.range (polytope_quadratic_problem Q b a))

                                                                                              
                                                           
                                                                                            
                             

example : @recovered_6 = (by first | exact @_root_.polytope_quadratic_optimal_value | (apply _root_.polytope_quadratic_optimal_value <;> assumption) | (intros; apply _root_.polytope_quadratic_optimal_value <;> assumption)) := rfl
#print axioms recovered_6

theorem recovered_7
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) :
    polytope_quadratic_optimal_value Q b a =
      sInf (Set.range (polytope_quadratic_problem Q b a)) := by
  first
  | exact _root_.polytope_quadratic_optimal_value_eq_sInf
  | exact _root_.polytope_quadratic_optimal_value_eq_sInf (Q := Q) (b := b) (a := a)
  | solve | apply _root_.polytope_quadratic_optimal_value_eq_sInf <;> assumption
  | solve | symm; apply _root_.polytope_quadratic_optimal_value_eq_sInf <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_2be8a6adc94ff15ffa396287
