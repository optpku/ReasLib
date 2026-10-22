import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_16
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_17
import ReasLib.Analysis.Optimization.BlockConditionalGradient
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

                                                                                                  
                                                                                                 
                                                                                                  
                                                                    

                                                                               
                                                                                              
                                                                
                                  
                                                                                                 
                                              
                                                                        
                

                                                                                                 
                                                                                          
                                                                                                  
                                                                                             
          

                                                                                                   
                                                                                         
                                                                                                
                                      
                                                                                                  
                                                                                              
                                                              

class recovered_structure_0
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : ℕ → X) (sampled_block : ℕ → ι)
    (point : (k : ℕ) → Ei (sampled_block k))
    (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop where
                                              
  zero_mem_effective_domain : x 0 ∈ effective_domain (PiLp.separableSum g)
                                                                                             
  argmin_mem (k : ℕ) :
    point k ∈ partial_conditional_gradient_argmin g block_gradient (x k) (sampled_block k)
                                                                               
  step_eq (k : ℕ) :
    x (k + 1) =
      x k + 𝒰[sampled_block k] ((t k : ℝ) • (point k - x k (sampled_block k)))

                                                                             
                                                                     
                                                          

theorem recovered_structure_equivalence_0 (g : (i : ι) → Ei i → EReal) (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i) (x : ℕ → X) (sampled_block : ℕ → ι) (point : (k : ℕ) → Ei (sampled_block k)) (t : ℕ → Set.Icc (0 : ℝ) 1) : recovered_structure_0 (g := g) (block_gradient := block_gradient) (x := x) (sampled_block := sampled_block) (point := point) (t := t) ↔ (_root_.is_randomized_generalized_block_conditional_gradient_trajectory g block_gradient x sampled_block point t) := by
  constructor
  · intro h; exact ⟨h.zero_mem_effective_domain, h.argmin_mem, h.step_eq⟩
  · rintro ⟨h0, ha, hs⟩; exact ⟨h0, ha, hs⟩
#print axioms recovered_structure_equivalence_0
abbrev is_randomized_generalized_block_conditional_gradient_trajectory := @recovered_structure_0

theorem recovered_1
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → X} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t) :
    x 0 ∈ effective_domain (PiLp.separableSum g) := by
  exact h.zero_mem_effective_domain
#print axioms recovered_1
alias «is_randomized_generalized_block_conditional_gradient_trajectory_zero» := recovered_1

theorem recovered_2
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → X} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t)
    (k : ℕ) :
    point k ∈ partial_conditional_gradient_argmin g block_gradient (x k) (sampled_block k) := by
  exact h.argmin_mem k
#print axioms recovered_2
alias «is_randomized_generalized_block_conditional_gradient_trajectory_argmin» := recovered_2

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
  exact h.step_eq k
#print axioms recovered_3
alias «is_randomized_generalized_block_conditional_gradient_trajectory_step» := recovered_3
end


end


end Recovery_F_48072d0ab416df279c4961f0
