import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8bd596ff8cadfc4948596701





                                                                               

universe u

noncomputable section

section

                                                                                                
                                            

                                                                                                   
               
                                                         
                                                                                     
                                                                            
                                              

                                                               
                                                                              
                                                                                         

                                                                                                 
                                                                                           
                                                                         

                                                                                              
            

                                                                                         
                                                                                    

def recovered_0 (k : ℕ) : ℝ :=
  2 / (k + 2 : ℝ)

                                                                                               
                         

example : @recovered_0 = @_root_.conditional_gradient_predefined_diminishing_stepsize := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (k : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize k = 2 / (k + 2 : ℝ) := by
  first
  | exact _root_.conditional_gradient_predefined_diminishing_stepsize_eq
  | exact _root_.conditional_gradient_predefined_diminishing_stepsize_eq (k := k)
  | solve | apply _root_.conditional_gradient_predefined_diminishing_stepsize_eq <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                             
                                                            
                                                                                           
                                                                                                 

def recovered_2
    (Sx : ℝ) (Lf : NNReal) (x p : E) : ℝ :=
  if ‖p - x‖ = 0 ∨ Lf = 0 then 1
  else min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)))

                                                                                                 

example : @recovered_2 = @_root_.conditional_gradient_adaptive_stepsize := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (Sx : ℝ) (Lf : NNReal) (x p : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x p =
      if ‖p - x‖ = 0 ∨ Lf = 0 then 1
      else min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) := by
  first
  | exact _root_.conditional_gradient_adaptive_stepsize_eq
  | exact _root_.conditional_gradient_adaptive_stepsize_eq (Sx := Sx) (Lf := Lf) (x := x) (p := p)
  | solve | apply _root_.conditional_gradient_adaptive_stepsize_eq <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (Sx : ℝ) (Lf : NNReal) (x : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x x = 1 := by
  first
  | exact _root_.conditional_gradient_adaptive_stepsize_eq_one_of_eq
  | exact _root_.conditional_gradient_adaptive_stepsize_eq_one_of_eq (Sx := Sx) (Lf := Lf) (x := x)
  | solve | apply _root_.conditional_gradient_adaptive_stepsize_eq_one_of_eq <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (Sx : ℝ) (x p : E) {Lf : NNReal} (hLf : Lf = 0) :
    conditional_gradient_adaptive_stepsize Sx Lf x p = 1 := by
  first
  | exact _root_.conditional_gradient_adaptive_stepsize_eq_one_of_Lf_eq_zero
  | exact _root_.conditional_gradient_adaptive_stepsize_eq_one_of_Lf_eq_zero (Sx := Sx) (x := x) (p := p) (Lf := Lf) (hLf := hLf)
  | solve | apply _root_.conditional_gradient_adaptive_stepsize_eq_one_of_Lf_eq_zero <;> assumption

#print axioms recovered_5

theorem recovered_6
    (Sx : ℝ) {Lf : NNReal} {x p : E} (hp : p ≠ x) (hLf : Lf ≠ 0) :
    conditional_gradient_adaptive_stepsize Sx Lf x p =
      min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) := by
  first
  | exact _root_.conditional_gradient_adaptive_stepsize_of_ne
  | exact _root_.conditional_gradient_adaptive_stepsize_of_ne (Sx := Sx) (Lf := Lf) (x := x) (p := p) (hp := hp) (hLf := hLf)
  | solve | apply _root_.conditional_gradient_adaptive_stepsize_of_ne <;> assumption

#print axioms recovered_6
end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                              
                                                                                    
                           

def recovered_7
    (F : E → EReal) (x p : E) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩
    {t | IsMinOn (fun u ↦ F (x + u • (p - x))) (Set.Icc (0 : ℝ) 1) t}

                                                                                              
                                                                   

example : @recovered_7 = @_root_.conditional_gradient_exact_line_search_stepsizes := rfl
#print axioms recovered_7

@[simp] theorem recovered_8
    {F : E → EReal} {x p : E} {t : ℝ} :
    t ∈ conditional_gradient_exact_line_search_stepsizes F x p ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun u ↦ F (x + u • (p - x))) (Set.Icc (0 : ℝ) 1) t := by
  first
  | exact _root_.mem_conditional_gradient_exact_line_search_stepsizes_iff
  | exact _root_.mem_conditional_gradient_exact_line_search_stepsizes_iff (F := F) (x := x) (p := p) (t := t)
  | solve | apply _root_.mem_conditional_gradient_exact_line_search_stepsizes_iff <;> assumption

#print axioms recovered_8
end

section

                                                                                               
                                            

def recovered_9
    (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ k : ℕ, (t k : ℝ) = conditional_gradient_predefined_diminishing_stepsize k


example : @recovered_9 = @_root_.uses_generalized_conditional_gradient_predefined_stepsize_rule := rfl
#print axioms recovered_9
end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable (f : E → ℝ) (g : E → EReal)

local notation "F" => composite_model_objective f.toEReal g

                                                                                           
                                                                                                  
                     

def recovered_10
    (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ k : ℕ,
    (t k : ℝ) ∈ conditional_gradient_exact_line_search_stepsizes F (x k) (p k)


example : @recovered_10 = @_root_.uses_generalized_conditional_gradient_exact_line_search_rule := rfl
#print axioms recovered_10
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → ℝ) (g : E → EReal)

                                                                                           
                                                                                         
                                                                               

def recovered_11
    (Lf : NNReal) (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ k : ℕ,
    S[f, g](x k) ≠ ⊤ ∧
      S[f, g](x k) ≠ ⊥ ∧
      (t k : ℝ) =
        conditional_gradient_adaptive_stepsize (S[f, g](x k)).toReal Lf (x k) (p k)

                                                                       

example : @recovered_11 = @_root_.uses_generalized_conditional_gradient_adaptive_stepsize_rule := rfl
#print axioms recovered_11

def recovered_12
    (Lf : NNReal) (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  uses_generalized_conditional_gradient_adaptive_stepsize_rule f g Lf x p t ∨
    uses_generalized_conditional_gradient_exact_line_search_rule f g x p t

                                                                                         
                                                                                                
          

example : @recovered_12 = @_root_.uses_generalized_conditional_gradient_adaptive_or_exact_stepsize_rule := rfl
#print axioms recovered_12

def recovered_13
    (Lf : NNReal) (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  uses_generalized_conditional_gradient_predefined_stepsize_rule t ∨
    uses_generalized_conditional_gradient_adaptive_or_exact_stepsize_rule f g Lf x p t


example : @recovered_13 = @_root_.uses_generalized_conditional_gradient_standard_stepsize_rule := rfl
#print axioms recovered_13
end


end


end Recovery_F_8bd596ff8cadfc4948596701
