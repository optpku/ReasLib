import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_65
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_241e936bcb9aa2531bd00bdf

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







                                                                               

noncomputable section

universe u

open Metric
open AffineMap

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                           
                                                                                                 

                                                                         
                                                                                
                                                        
                                                       

                                                                                             
                                                                                             
                                                                                          
                                                                                            
                                                                                     
                                                                                          
                                                         

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

local notation "P" => metricProjectionOfComplete C hC_nonempty hC_complete hC_convex

                                                                                          
                                            

private lemma recovered_0
    (x : E) (t : ℝ) (ht : 0 ≤ t) :
    P ((P x : E) + t • (x - P x)) = P x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_65.0.metricProjection_eq_along_projection_ray")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_65.0.metricProjection_eq_along_projection_ray") (x := x) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_65.0.metricProjection_eq_along_projection_ray") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_65.0.metricProjection_eq_along_projection_ray") <;> assumption

#print axioms recovered_0

lemma recovered_1 (x : E) :
    (P x : E) ∈ P[C] x := by
  first
  | exact _root_.metricProjection_mem_projection_mapping
  | exact _root_.metricProjection_mem_projection_mapping (x := x)
  | solve | apply _root_.metricProjection_mem_projection_mapping <;> assumption
  | solve | symm; apply _root_.metricProjection_mem_projection_mapping <;> assumption

#print axioms recovered_1

lemma recovered_2
    (x c : E) (hc : c ∈ C) (hcmin : ‖x - c‖ = ‖x - P x‖) :
    c = (P x : E) := by
  first
  | exact _root_.metricProjection_eq_of_norm_eq_norm_sub_metricProjection
  | exact _root_.metricProjection_eq_of_norm_eq_norm_sub_metricProjection (x := x) (c := c) (hc := hc) (hcmin := hcmin)
  | solve | apply _root_.metricProjection_eq_of_norm_eq_norm_sub_metricProjection <;> assumption
  | solve | symm; apply _root_.metricProjection_eq_of_norm_eq_norm_sub_metricProjection <;> assumption

#print axioms recovered_2

lemma recovered_3
    (x c y : E) (lam : ℝ) (hlam : 0 ≤ lam) :
    (lam / 2) * ‖y - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      ((lam + 1) / 2) * ‖y - lineMap x c (lam / (lam + 1))‖ ^ (2 : ℕ) +
        (lam / (2 * (lam + 1))) * ‖x - c‖ ^ (2 : ℕ) := by
  first
  | exact _root_.two_point_quadratic_eq_completed_square
  | exact _root_.two_point_quadratic_eq_completed_square (x := x) (c := c) (y := y) (lam := lam) (hlam := hlam)
  | solve | apply _root_.two_point_quadratic_eq_completed_square <;> assumption
  | solve | symm; apply _root_.two_point_quadratic_eq_completed_square <;> assumption

#print axioms recovered_3

theorem recovered_4
    (lam : ℝ) (hlam : 0 ≤ lam) (x : E) :
    prox[fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)] x =
      {lineMap x (P x) (lam / (lam + 1))} := by
  first
  | exact _root_.prox_half_sq_infDist_eq_singleton_metricProjection
  | exact _root_.prox_half_sq_infDist_eq_singleton_metricProjection (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_half_sq_infDist_eq_singleton_metricProjection <;> assumption
  | solve | symm; apply _root_.prox_half_sq_infDist_eq_singleton_metricProjection <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_241e936bcb9aa2531bd00bdf
