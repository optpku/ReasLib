import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.StrongConvexity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_805e02598a4a94fd3b61201b




                                                                               

universe u

section

variable {E : Type u}

                                                        
                                                                                               
                                                                                              
                                                                                              
                                                                                       
                                        

                                                                                             
                                                                                    
                                                                                                
                                                                                               
                                 
                                                                                              
                                                                                              
                                                           
                                                                                          
                                                                              

private theorem recovered_0
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    effective_domain (fun x ↦ f x + g x) = effective_domain f ∩ effective_domain g := by
  first
  | exact _root_.effective_domain_add_eq_inter
  | exact _root_.effective_domain_add_eq_inter (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot)
  | solve | apply _root_.effective_domain_add_eq_inter <;> assumption
  | solve | symm; apply _root_.effective_domain_add_eq_inter <;> assumption

#print axioms recovered_0

private theorem recovered_1
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain (fun z ↦ f z + g z)) :
    (f x + g x).toReal = (f x).toReal + (g x).toReal := by
  first
  | exact _root_.toReal_add_eq_of_mem_effective_domain_add
  | exact _root_.toReal_add_eq_of_mem_effective_domain_add (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (x := x) (hx := hx)
  | solve | apply _root_.toReal_add_eq_of_mem_effective_domain_add <;> assumption
  | solve | symm; apply _root_.toReal_add_eq_of_mem_effective_domain_add <;> assumption

#print axioms recovered_1
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                               
                                                                                               
                          

theorem recovered_2
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg_ne_bot : ∀ x, g x ≠ ⊥)
    (hg : ConvexOn ℝ (effective_domain g) (fun x ↦ (g x).toReal)) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  first
  | exact _root_.is_strongly_convex_function_add_of_convexOn_toReal
  | exact _root_.is_strongly_convex_function_add_of_convexOn_toReal (f := f) (g := g) (σ := σ) (hf := hf) (hg_ne_bot := hg_ne_bot) (hg := hg)
  | solve | apply _root_.is_strongly_convex_function_add_of_convexOn_toReal <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function_add_of_convexOn_toReal <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg : is_convex_function g) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  first
  | exact _root_.is_strongly_convex_function_add_of_is_convex_function
  | exact _root_.is_strongly_convex_function_add_of_is_convex_function (f := f) (g := g) (σ := σ) (hf := hf) (hg := hg) (hg_ne_bot := hg_ne_bot)
  | solve | apply _root_.is_strongly_convex_function_add_of_is_convex_function <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function_add_of_is_convex_function <;> assumption

#print axioms recovered_3
end



end Recovery_F_805e02598a4a94fd3b61201b
