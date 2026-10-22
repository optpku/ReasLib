import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Text_13_2
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_4
import ReasLib.Analysis.Optimization.ConditionalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_77221329a5121d428dfcf74a




                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                            
                                       

                                                                               
                                                                                        
                                                                                                

                                                                                                  
                                                                                               
                                                                                                
                   

                                                                                  
                                       

def recovered_0
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  fun p ↦
    generalized_conditional_gradient_subproblem f g x x -
      generalized_conditional_gradient_subproblem f g x p

                                                                                            
                                                                                              
                                            
                                   
                                                                                            
                                           

example : @recovered_0 = (by first | exact @_root_.generalized_conditional_gradient_gap_objective | (apply _root_.generalized_conditional_gradient_gap_objective <;> assumption) | (intros; apply _root_.generalized_conditional_gradient_gap_objective <;> assumption)) := rfl
#print axioms recovered_0
abbrev generalized_conditional_gradient_gap_objective
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  fun p ↦
    generalized_conditional_gradient_subproblem f g x x -
      generalized_conditional_gradient_subproblem f g x p

                                                                                            
                                                                                              
                                            
                                   
                                                                                            
                                           

theorem recovered_1
    (f : E → ℝ) (g : E → EReal) (x p : E) :
    generalized_conditional_gradient_gap_objective f g x p =
      ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p := by
  first
  | exact _root_.generalized_conditional_gradient_gap_objective_apply
  | exact _root_.generalized_conditional_gradient_gap_objective_apply (f := f) (g := g) (x := x) (p := p)
  | solve | apply _root_.generalized_conditional_gradient_gap_objective_apply <;> assumption
  | solve | symm; apply _root_.generalized_conditional_gradient_gap_objective_apply <;> assumption

#print axioms recovered_1
alias «generalized_conditional_gradient_gap_objective_apply» := recovered_1

def recovered_2
    (f : E → ℝ) (g : E → EReal) (x : E) : EReal :=
  sSup (Set.range (generalized_conditional_gradient_gap_objective f g x))

                                                                                                  
                              

example : @recovered_2 = (by first | exact @_root_.generalized_conditional_gradient_norm | (apply _root_.generalized_conditional_gradient_norm <;> assumption) | (intros; apply _root_.generalized_conditional_gradient_norm <;> assumption)) := rfl
#print axioms recovered_2
abbrev generalized_conditional_gradient_norm
    (f : E → ℝ) (g : E → EReal) (x : E) : EReal :=
  sSup (Set.range (generalized_conditional_gradient_gap_objective f g x))

                                                                                                  
                              

                                                                                                    
                                                                      
                                                                                                 
                          

theorem recovered_3
    (f : E → ℝ) (g : E → EReal) (x : E) :
    S[f, g](x) = sSup (Set.range (generalized_conditional_gradient_gap_objective f g x)) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective (f := f) (g := g) (x := x)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective <;> assumption
  | solve | symm; apply _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective <;> assumption

#print axioms recovered_3
alias «generalized_conditional_gradient_norm_eq_sSup_gap_objective» := recovered_3

theorem recovered_4
    (f : E → ℝ) (g : E → EReal) (x : E) :
    S[f, g](x) =
      sSup (Set.range (fun p ↦ ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p)) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub (f := f) (g := g) (x := x)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub <;> assumption
  | solve | symm; apply _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub <;> assumption

#print axioms recovered_4
alias «generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub» := recovered_4

lemma recovered_5
    {f : E → ℝ} {g : E → EReal} {x y z : E}
    (hzy :
      generalized_conditional_gradient_subproblem f g x z ≤
        generalized_conditional_gradient_subproblem f g x y) :
    generalized_conditional_gradient_gap_objective f g x y ≤
      generalized_conditional_gradient_gap_objective f g x z := by
                                                                                                 
                      
  rw [generalized_conditional_gradient_gap_objective]
  rw [generalized_conditional_gradient_gap_objective]
  exact EReal.sub_le_sub le_rfl hzy
#print axioms recovered_5
alias «generalized_conditional_gradient_gap_objective_le_of_subproblem_le» := recovered_5

theorem recovered_6
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    IsGreatest (Set.range (generalized_conditional_gradient_gap_objective f g x))
      (generalized_conditional_gradient_gap_objective f g x p) := by
  first
  | exact _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin (f := f) (g := g) (x := x) (p := p) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin <;> assumption
  | solve | symm; apply _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin <;> assumption

#print axioms recovered_6
alias «generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin» := recovered_6

theorem recovered_7
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    S[f, g](x) = generalized_conditional_gradient_gap_objective f g x p := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin (f := f) (g := g) (x := x) (p := p) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin <;> assumption
  | solve | symm; apply _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin <;> assumption

#print axioms recovered_7
alias «generalized_conditional_gradient_norm_eq_of_mem_argmin» := recovered_7
end


end


end Recovery_F_77221329a5121d428dfcf74a
