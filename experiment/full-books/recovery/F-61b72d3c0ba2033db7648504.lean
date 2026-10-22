import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import ReasLib.Analysis.Optimization.ADMM
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_61b72d3c0ba2033db7648504







                                                                               

noncomputable section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}

                                                                                                 
                          

                                                                                             
                                                                                             
                                                                                            
                                                                                               
                                                                                             
                                                                                               
                                                                                                  
                                                                                             
                                                                                               

                                                                                              

abbrev recovered_0 (h₁ : X → EReal) (h₂ : Z → EReal) : X × Z → EReal :=
  composite_model_objective (h₁ ∘ Prod.fst) (h₂ ∘ Prod.snd)

                                                          

example : @recovered_0 = (by first | exact @_root_.admm_objective | (apply _root_.admm_objective <;> assumption) | (intros; apply _root_.admm_objective <;> assumption)) := rfl
#print axioms recovered_0

                                                                                            
                 
                                                                       

@[simp] theorem recovered_1
    (h₁ : X → EReal) (h₂ : Z → EReal) (x : X) (z : Z) :
    H[h₁, h₂] (x, z) = h₁ x + h₂ z := by
  first
  | exact _root_.admm_objective_apply
  | exact _root_.admm_objective_apply (h₁ := h₁) (h₂ := h₂) (x := x) (z := z)
  | solve | apply _root_.admm_objective_apply <;> assumption
  | solve | symm; apply _root_.admm_objective_apply <;> assumption

#print axioms recovered_1
end

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable {𝕜 : Type*} [Semiring 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommMonoid Z] [Module 𝕜 Z]
variable [AddCommMonoid Y] [Module 𝕜 Y]

                                                                       

def recovered_2
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : Set (X × Z) :=
  {xz | A xz.1 + B xz.2 = c}

                                                                                         
                                       
                                                                                     

example : @recovered_2 = (by first | exact @_root_.admm_feasible_set | (apply _root_.admm_feasible_set <;> assumption) | (intros; apply _root_.admm_feasible_set <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) (x : X) (z : Z) :
    (x, z) ∈ admm_feasible_set A B c ↔ A x + B z = c := by
  first
  | exact _root_.mem_admm_feasible_set
  | exact _root_.mem_admm_feasible_set (A := A) (B := B) (c := c) (x := x) (z := z)
  | solve | apply _root_.mem_admm_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_admm_feasible_set <;> assumption

#print axioms recovered_3

def recovered_4
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : EReal :=
  sInf (Set.range (constrained_problem_objective
    (H[h₁, h₂]) (admm_feasible_set A B c)))

                                                                  

example : @recovered_4 = (by first | exact @_root_.admm_problem_value | (apply _root_.admm_problem_value <;> assumption) | (intros; apply _root_.admm_problem_value <;> assumption)) := rfl
#print axioms recovered_4

                                                                                        

theorem recovered_5
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) :
    H_opt[h₁, h₂; A, B, c] =
      sInf (Set.range (constrained_problem_objective
        (H[h₁, h₂]) (admm_feasible_set A B c))) := by
  first
  | exact _root_.admm_problem_value_eq_sInf
  | exact _root_.admm_problem_value_eq_sInf (h₁ := h₁) (h₂ := h₂) (A := A) (B := B) (c := c)
  | solve | apply _root_.admm_problem_value_eq_sInf <;> assumption
  | solve | symm; apply _root_.admm_problem_value_eq_sInf <;> assumption

#print axioms recovered_5
end

section

variable {X : Type u} {Z : Type v}
variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
variable [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]

                                                                                               
                                                                                                
                                      

end


end


end Recovery_F_61b72d3c0ba2033db7648504
