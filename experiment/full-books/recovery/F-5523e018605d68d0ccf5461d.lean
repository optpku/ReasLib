import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.QuadraticProximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5523e018605d68d0ccf5461d





                                                                               

open Matrix
open scoped RealInnerProductSpace

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                         

                                                             
                                                                                               
                                                                
                                                                                               

                                                                                              
                                                                                        
                                                                                                
                     
                                                                                     
                                                  

                                                                                              
                                       

noncomputable def recovered_0 (A : Matrix ι ι ℝ) (b x : E) : E :=
  ((A + 1)⁻¹).toEuclideanLin (x - b)

                                                                                     
                                                         

example : @recovered_0 = (by first | exact @_root_.quadratic_prox_center | (apply _root_.quadratic_prox_center <;> assumption) | (intros; apply _root_.quadratic_prox_center <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (A : Matrix ι ι ℝ) (b x y : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)

                                                                                                  
                                                                           

example : @recovered_1 = (by first | exact @_root_.quadratic_penalized_value | (apply _root_.quadratic_penalized_value <;> assumption) | (intros; apply _root_.quadratic_penalized_value <;> assumption)) := rfl
#print axioms recovered_1

def recovered_2 (A : Matrix ι ι ℝ) (z : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin z, z⟫ + (1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)

                                                                                               
                           
                                                                                      
                       

example : @recovered_2 = (by first | exact @_root_.quadratic_prox_error | (apply _root_.quadratic_prox_error <;> assumption) | (intros; apply _root_.quadratic_prox_error <;> assumption)) := rfl
#print axioms recovered_2

lemma recovered_3
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : E) :
    (A + 1).toEuclideanLin (quadratic_prox_center A b x) = x - b := by
  first
  | exact _root_.shifted_inverse_solves_quadratic_normal_equation
  | exact _root_.shifted_inverse_solves_quadratic_normal_equation (A := A) (hA := hA) (b := b) (x := x)
  | solve | apply _root_.shifted_inverse_solves_quadratic_normal_equation <;> assumption
  | solve | symm; apply _root_.shifted_inverse_solves_quadratic_normal_equation <;> assumption

#print axioms recovered_3

lemma recovered_4
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x z : E) :
    quadratic_penalized_value A b x (quadratic_prox_center A b x + z) =
      quadratic_penalized_value A b x (quadratic_prox_center A b x) + quadratic_prox_error A z := by
  first
  | exact _root_.quadratic_penalized_value_center_add_error
  | exact _root_.quadratic_penalized_value_center_add_error (A := A) (hA := hA) (b := b) (x := x) (z := z)
  | solve | apply _root_.quadratic_penalized_value_center_add_error <;> assumption
  | solve | symm; apply _root_.quadratic_penalized_value_center_add_error <;> assumption

#print axioms recovered_4

lemma recovered_5
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (z : E) :
    0 ≤ quadratic_prox_error A z := by
  first
  | exact _root_.quadratic_prox_error_nonneg
  | exact _root_.quadratic_prox_error_nonneg (A := A) (hA := hA) (z := z)
  | solve | apply _root_.quadratic_prox_error_nonneg <;> assumption
  | solve | symm; apply _root_.quadratic_prox_error_nonneg <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : E) :
    prox[fun y : E ↦ (((1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ : ℝ) : EReal)] x =
      {((A + 1)⁻¹).toEuclideanLin (x - b)} := by
  first
  | exact _root_.prox_quadratic_affine_function_eq_singleton
  | exact _root_.prox_quadratic_affine_function_eq_singleton (A := A) (hA := hA) (b := b) (x := x)
  | solve | apply _root_.prox_quadratic_affine_function_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_quadratic_affine_function_eq_singleton <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_5523e018605d68d0ccf5461d
