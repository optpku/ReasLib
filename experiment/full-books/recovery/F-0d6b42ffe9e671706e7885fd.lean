import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Optimization.Lagrangian
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0d6b42ffe9e671706e7885fd



                                                                               

noncomputable section

universe u

                                                                                                  
                                                                                               
                                                                                               
                                                                                             
                                                                                                 
                                                                                   

section

variable {E : Type u} {m : ℕ}
variable (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))

local notation "MultiplierSpace" => EuclideanSpace ℝ (Fin m)

                                                                                                    

def recovered_0 (multiplier : MultiplierSpace) : E → ℝ :=
  fun x ↦ f x + dotProduct multiplier (g x)

                                                                                    
                                                                                               
                     

example : @recovered_0 = (by first | exact @_root_.lagrangian | (apply _root_.lagrangian <;> assumption) | (intros; apply _root_.lagrangian <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (multiplier : MultiplierSpace) (x : E) :
    lagrangian f g multiplier x = f x + dotProduct multiplier (g x) := by
  first
  | exact _root_.lagrangian_apply
  | exact _root_.lagrangian_apply (multiplier := multiplier) (x := x)
  | solve | apply _root_.lagrangian_apply <;> assumption
  | solve | symm; apply _root_.lagrangian_apply <;> assumption

#print axioms recovered_1

def recovered_2 (multiplier : MultiplierSpace) : EReal :=
  sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X)

                                                                                          
                   
                                                                                         
                       

example : @recovered_2 = (by first | exact @_root_.lagrangian_dual_objective | (apply _root_.lagrangian_dual_objective <;> assumption) | (intros; apply _root_.lagrangian_dual_objective <;> assumption)) := rfl
#print axioms recovered_2

theorem recovered_3
    (multiplier : MultiplierSpace) :
    lagrangian_dual_objective X f g multiplier =
      sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X) := by
  first
  | exact _root_.lagrangian_dual_objective_eq_sInf
  | exact _root_.lagrangian_dual_objective_eq_sInf (multiplier := multiplier)
  | solve | apply _root_.lagrangian_dual_objective_eq_sInf <;> assumption
  | solve | symm; apply _root_.lagrangian_dual_objective_eq_sInf <;> assumption

#print axioms recovered_3

def recovered_4 : Set MultiplierSpace :=
  {multiplier | ∀ i : Fin m, 0 ≤ multiplier i} ∩
    effective_domain (fun μ ↦ -lagrangian_dual_objective X f g μ)

                                                                                                 
                                                      
                                                                                              
                                        

example : @recovered_4 = (by first | exact @_root_.lagrangian_dual_effective_domain | (apply _root_.lagrangian_dual_effective_domain <;> assumption) | (intros; apply _root_.lagrangian_dual_effective_domain <;> assumption)) := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (multiplier : MultiplierSpace) :
    multiplier ∈ lagrangian_dual_effective_domain X f g ↔
      (∀ i : Fin m, 0 ≤ multiplier i) ∧ ⊥ < lagrangian_dual_objective X f g multiplier := by
  first
  | exact _root_.mem_lagrangian_dual_effective_domain
  | exact _root_.mem_lagrangian_dual_effective_domain (multiplier := multiplier)
  | solve | apply _root_.mem_lagrangian_dual_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_lagrangian_dual_effective_domain <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_0d6b42ffe9e671706e7885fd
