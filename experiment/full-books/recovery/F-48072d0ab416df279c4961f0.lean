import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_48072d0ab416df279c4961f0








                                                                               

noncomputable section

universe v

open scoped Gradient

section

variable {ι : Type v} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]

local notation "X" => PiLp 2 Ei

                                                                                                  
                                                                                                 
                                                                                                  
                                                                    

                                                                               
                                                                                              
                                                                
                                  
                                                                                                 
                                              
                                                                        
                

                                                                                                 
                                                                                          
                                                                                                  
                                                                                             
          

                                                                                                   
                                                                                         
                                                                                                
                                      
                                                                                                  
                                                                                              
                                                              


theorem recovered_1
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → X} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t) :
    x 0 ∈ effective_domain (PiLp.separableSum g) := by
  first
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_zero
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_zero (g := g) (block_gradient := block_gradient) (x := x) (sampled_block := sampled_block) (point := point) (t := t) (h := h)
  | solve | apply _root_.is_randomized_generalized_block_conditional_gradient_trajectory_zero <;> assumption

#print axioms recovered_1

theorem recovered_2
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → X} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t)
    (k : ℕ) :
    point k ∈ partial_conditional_gradient_argmin g block_gradient (x k) (sampled_block k) := by
  first
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_argmin
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_argmin (g := g) (block_gradient := block_gradient) (x := x) (sampled_block := sampled_block) (point := point) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_randomized_generalized_block_conditional_gradient_trajectory_argmin <;> assumption

#print axioms recovered_2

theorem recovered_3
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → X} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t)
    (k : ℕ) :
    x (k + 1) =
      x k + 𝒰[sampled_block k] ((t k : ℝ) • (point k - x k (sampled_block k))) := by
  first
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_step
  | exact _root_.is_randomized_generalized_block_conditional_gradient_trajectory_step (g := g) (block_gradient := block_gradient) (x := x) (sampled_block := sampled_block) (point := point) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_randomized_generalized_block_conditional_gradient_trajectory_step <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_48072d0ab416df279c4961f0
