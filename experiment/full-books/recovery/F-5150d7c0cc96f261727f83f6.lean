import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5150d7c0cc96f261727f83f6

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

noncomputable section

open Matrix

section

variable {n l : ℕ}

local notation "E" => Fin n → ℝ

                                                                                            
                                                                  

                                                                   
                                                                                           
                                                                                        
                               
                                                                                           
                                                                                      
                                                                 
                                                                                        
                                                                                  
                                                                                
                         
                                                                                              
                                                                                              
                                                                                        
                                                                                             

                                                                                                
                                                                                   
                                                                                               
                                                                                  
                                                                                                 
                                                                                              
                                                                                                
                                                                                              
                                                                                                

                                                            
                                                                          
                                       

def recovered_0
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) : Fin l → ℝ :=
  fun i ↦ dotProduct (a i) (Q *ᵥ xk + b)

                                                                                                  
                                                       
                                                                                

example : @recovered_0 = @_root_.polytope_quadratic_vertex_linear_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) (i : Fin l) :
    polytope_quadratic_vertex_linear_objective Q b a xk i =
      dotProduct (a i) (Q *ᵥ xk + b) := by
  first
  | exact _root_.polytope_quadratic_vertex_linear_objective_apply
  | exact _root_.polytope_quadratic_vertex_linear_objective_apply (Q := Q) (b := b) (a := a) (xk := xk) (i := i)
  | solve | apply _root_.polytope_quadratic_vertex_linear_objective_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (a : Fin l → E) (i : Fin l) :
    a i ∈ polytope_quadratic_feasible_set a := by
  first
  | exact _root_.polytope_quadratic_vertex_mem_feasible_set
  | exact _root_.polytope_quadratic_vertex_mem_feasible_set (a := a) (i := i)
  | solve | apply _root_.polytope_quadratic_vertex_mem_feasible_set <;> assumption

#print axioms recovered_2

theorem recovered_3
    {Q : Matrix (Fin n) (Fin n) ℝ} {b : E} {a : Fin l → E} {xk : E} {i : Fin l}
    (hi :
      i ∈ unconstrained_problem_solutions
        (polytope_quadratic_vertex_linear_objective Q b a xk)) :
    IsMinOn (fun y ↦ dotProduct y (Q *ᵥ xk + b)) (polytope_quadratic_feasible_set a) (a i) := by
  first
  | exact _root_.polytope_quadratic_linearized_isMinOn_feasible_set_of_mem_vertex_argmin
  | exact _root_.polytope_quadratic_linearized_isMinOn_feasible_set_of_mem_vertex_argmin (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hi := hi)
  | solve | apply _root_.polytope_quadratic_linearized_isMinOn_feasible_set_of_mem_vertex_argmin <;> assumption

#print axioms recovered_3

def recovered_4
    (a : Fin l → E) (xk : E) (i : Fin l) : E :=
  a i - xk

                                                                                                  
                                 
                                                           

example : @recovered_4 = @_root_.polytope_quadratic_conditional_gradient_direction := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (a : Fin l → E) (xk : E) (i : Fin l) :
    polytope_quadratic_conditional_gradient_direction a xk i = a i - xk := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_direction_eq
  | exact _root_.polytope_quadratic_conditional_gradient_direction_eq (a := a) (xk := xk) (i := i)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_direction_eq <;> assumption

#print axioms recovered_5

def recovered_6
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) (i : Fin l) : ℝ :=
  dotProduct (polytope_quadratic_conditional_gradient_direction a xk i)
    (Q *ᵥ xk + b)

                                                                                                 
                              
                                                            

example : @recovered_6 = @_root_.polytope_quadratic_conditional_gradient_directional_derivative := rfl
#print axioms recovered_6

@[simp] theorem recovered_7
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) (i : Fin l) :
    polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i =
      dotProduct (polytope_quadratic_conditional_gradient_direction a xk i)
        (Q *ᵥ xk + b) := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_directional_derivative_eq
  | exact _root_.polytope_quadratic_conditional_gradient_directional_derivative_eq (Q := Q) (b := b) (a := a) (xk := xk) (i := i)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_directional_derivative_eq <;> assumption

#print axioms recovered_7

def recovered_8
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (xk d : E) : ℝ :=
  -dotProduct d (Q *ᵥ xk + b) / dotProduct d (Q *ᵥ d)

                                                                                                
                                                
                                                                                     
                                      

example : @recovered_8 = @_root_.polytope_quadratic_exact_line_search_ratio := rfl
#print axioms recovered_8

@[simp] theorem recovered_9
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (xk d : E) :
    polytope_quadratic_exact_line_search_ratio Q b xk d =
      -dotProduct d (Q *ᵥ xk + b) / dotProduct d (Q *ᵥ d) := by
  first
  | exact _root_.polytope_quadratic_exact_line_search_ratio_eq
  | exact _root_.polytope_quadratic_exact_line_search_ratio_eq (Q := Q) (b := b) (xk := xk) (d := d)
  | solve | apply _root_.polytope_quadratic_exact_line_search_ratio_eq <;> assumption

#print axioms recovered_9

def recovered_10
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) (i : Fin l) : E :=
  let d := polytope_quadratic_conditional_gradient_direction a xk i
  xk + min (polytope_quadratic_exact_line_search_ratio Q b xk d) 1 • d

                                                                                                  
                                                                          
                                                                                            
                                                        

example : @recovered_10 = @_root_.polytope_quadratic_conditional_gradient_update := rfl
#print axioms recovered_10

theorem recovered_11
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : E) (a : Fin l → E) (xk : E) (i : Fin l) :
    polytope_quadratic_conditional_gradient_update Q b a xk i =
      let d := polytope_quadratic_conditional_gradient_direction a xk i
      xk + min (polytope_quadratic_exact_line_search_ratio Q b xk d) 1 • d := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_update_eq
  | exact _root_.polytope_quadratic_conditional_gradient_update_eq (Q := Q) (b := b) (a := a) (xk := xk) (i := i)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_update_eq <;> assumption

#print axioms recovered_11

private lemma recovered_12
    {Q : positiveDefiniteMatrices n} (x y : E) :
    dotProduct x (Q *ᵥ y) = dotProduct y (Q *ᵥ x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.positiveDefinite_dotProduct_mulVec_swap")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.positiveDefinite_dotProduct_mulVec_swap") (Q := Q) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.positiveDefinite_dotProduct_mulVec_swap") <;> assumption

#print axioms recovered_12

lemma recovered_13
    {Q : positiveDefiniteMatrices n} {b x d : E} {t : ℝ} :
    polytope_quadratic_objective Q b (x + t • d) =
      polytope_quadratic_objective Q b x +
        t * dotProduct d (Q *ᵥ x + b) +
        ((t ^ (2 : ℕ)) / 2) * dotProduct d (Q *ᵥ d) := by
  first
  | exact _root_.polytope_quadratic_objective_add_smul_direction_eq
  | exact _root_.polytope_quadratic_objective_add_smul_direction_eq (Q := Q) (b := b) (x := x) (d := d) (t := t)
  | solve | apply _root_.polytope_quadratic_objective_add_smul_direction_eq <;> assumption

#print axioms recovered_13

private lemma recovered_14
    {α κ : ℝ} (hκ : 0 < κ) (hratio : 0 ≤ -α / κ) :
    IsMinOn (fun t : ℝ ↦ t * α + ((t ^ (2 : ℕ)) / 2) * κ)
      (Set.Icc (0 : ℝ) 1) (min (-α / κ) 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.clipped_quadratic_ratio_isMinOn_unit_interval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.clipped_quadratic_ratio_isMinOn_unit_interval") (α := α) (κ := κ) (hκ := hκ) (hratio := hratio)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.clipped_quadratic_ratio_isMinOn_unit_interval") <;> assumption

#print axioms recovered_14

theorem recovered_15
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E} {xk : E} {i : Fin l}
    (hderiv :
      polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0) :
    min
        (polytope_quadratic_exact_line_search_ratio Q b xk
          (polytope_quadratic_conditional_gradient_direction a xk i))
        1 ∈
      conditional_gradient_exact_line_search_stepsizes
        (polytope_quadratic_objective Q b).toEReal
        xk (a i) := by
  first
  | exact _root_.polytope_quadratic_ratio_clip_mem_exact_line_search_stepsizes
  | exact _root_.polytope_quadratic_ratio_clip_mem_exact_line_search_stepsizes (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_ratio_clip_mem_exact_line_search_stepsizes <;> assumption

#print axioms recovered_15

private theorem recovered_16
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk : polytope_quadratic_feasible_set a} {i : Fin l}
    (hderiv :
      polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0) :
    0 ≤
      polytope_quadratic_exact_line_search_ratio Q b xk
        (polytope_quadratic_conditional_gradient_direction a xk i) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.polytope_quadratic_exact_line_search_ratio_nonneg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.polytope_quadratic_exact_line_search_ratio_nonneg") (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hderiv := hderiv)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_5.0.polytope_quadratic_exact_line_search_ratio_nonneg") <;> assumption

#print axioms recovered_16

theorem recovered_17
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk : polytope_quadratic_feasible_set a} {i : Fin l}
    (hderiv :
      polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0) :
    polytope_quadratic_conditional_gradient_update Q b a xk i ∈
      polytope_quadratic_feasible_set a := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_update_mem_feasible_set
  | exact _root_.polytope_quadratic_conditional_gradient_update_mem_feasible_set (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_update_mem_feasible_set <;> assumption

#print axioms recovered_17

def recovered_18
    (Q : positiveDefiniteMatrices n) (b : E) (a : Fin l → E)
    (xk : polytope_quadratic_feasible_set a) (i : Fin l)
    (hderiv :
      polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0) :
    polytope_quadratic_feasible_set a :=
  ⟨polytope_quadratic_conditional_gradient_update Q b a xk i,
    polytope_quadratic_conditional_gradient_update_mem_feasible_set hderiv⟩

                                                                                            
                                          

example : @recovered_18 = @_root_.polytope_quadratic_conditional_gradient_next_iterate := rfl
#print axioms recovered_18

@[simp] theorem recovered_19
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk : polytope_quadratic_feasible_set a} {i : Fin l}
    {hderiv :
      polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0} :
    ((polytope_quadratic_conditional_gradient_next_iterate Q b a xk i hderiv :
        polytope_quadratic_feasible_set a) : E) =
      polytope_quadratic_conditional_gradient_update Q b a xk i := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_next_iterate_coe
  | exact _root_.polytope_quadratic_conditional_gradient_next_iterate_coe (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_next_iterate_coe <;> assumption

#print axioms recovered_19


@[simp] theorem recovered_21
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk xNext : polytope_quadratic_feasible_set a} :
    polytope_quadratic_conditional_gradient_one_step Q b a xk xNext ↔
      ∃ i ∈
          unconstrained_problem_solutions
            (polytope_quadratic_vertex_linear_objective Q b a xk),
        ((0 ≤ polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i ∧
            xNext = xk) ∨
          ∃ hderiv :
            polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0,
            xNext =
              polytope_quadratic_conditional_gradient_next_iterate Q b a xk i hderiv) := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_one_step_iff
  | exact _root_.polytope_quadratic_conditional_gradient_one_step_iff (Q := Q) (b := b) (a := a) (xk := xk) (xNext := xNext)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_one_step_iff <;> assumption

#print axioms recovered_21

theorem recovered_22
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk : polytope_quadratic_feasible_set a} {i : Fin l}
    (hi :
      i ∈ unconstrained_problem_solutions
        (polytope_quadratic_vertex_linear_objective Q b a xk))
    (hderiv : 0 ≤ polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i) :
    polytope_quadratic_conditional_gradient_one_step Q b a xk xk := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_stop_one_step
  | exact _root_.polytope_quadratic_conditional_gradient_stop_one_step (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hi := hi) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_stop_one_step <;> assumption

#print axioms recovered_22

theorem recovered_23
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
    {xk : polytope_quadratic_feasible_set a} {i : Fin l}
    (hi :
      i ∈ unconstrained_problem_solutions
        (polytope_quadratic_vertex_linear_objective Q b a xk))
    (hderiv : polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i < 0) :
    polytope_quadratic_conditional_gradient_one_step Q b a xk
      (polytope_quadratic_conditional_gradient_next_iterate Q b a xk i hderiv) := by
  first
  | exact _root_.polytope_quadratic_conditional_gradient_update_one_step
  | exact _root_.polytope_quadratic_conditional_gradient_update_one_step (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hi := hi) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_conditional_gradient_update_one_step <;> assumption

#print axioms recovered_23

theorem recovered_24
    {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E} {xk : E} {i : Fin l}
    (hxk : xk ∈ polytope_quadratic_feasible_set a)
    (hi :
      i ∈ unconstrained_problem_solutions
        (polytope_quadratic_vertex_linear_objective Q b a xk))
    (hderiv : 0 ≤ polytope_quadratic_conditional_gradient_directional_derivative Q b a xk i) :
    IsMinOn (polytope_quadratic_problem Q b a) Set.univ xk := by
  first
  | exact _root_.polytope_quadratic_isMinOn_of_nonneg_directional_derivative
  | exact _root_.polytope_quadratic_isMinOn_of_nonneg_directional_derivative (Q := Q) (b := b) (a := a) (xk := xk) (i := i) (hxk := hxk) (hi := hi) (hderiv := hderiv)
  | solve | apply _root_.polytope_quadratic_isMinOn_of_nonneg_directional_derivative <;> assumption

#print axioms recovered_24
end


end


end Recovery_F_5150d7c0cc96f261727f83f6
