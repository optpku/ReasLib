import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_4
import ReasLib.Analysis.Optimization.LineSearch
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9155286d5caf9acd29a3dc19



                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                  
                                                                                              
                                                                                             
                                                                                              
                                                                                           
                                                                                    

                                                                                      
                                                                       
                                            

def recovered_0 (f : E → ℝ) (x : E) : Set ℝ :=
  {t | t ∈ Set.Ici (0 : ℝ) ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t}

                                                                                                   
                                                                                                 
                   
                                                                                            
                                                                     

example : @recovered_0 = @_root_.exact_line_search_stepsizes := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → ℝ} {x : E} {t : ℝ} :
    t ∈ exact_line_search_stepsizes f x ↔
      0 ≤ t ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t := by
  first
  | exact _root_.mem_exact_line_search_stepsizes_iff
  | exact _root_.mem_exact_line_search_stepsizes_iff (f := f) (x := x) (t := t)
  | solve | apply _root_.mem_exact_line_search_stepsizes_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : E → ℝ) (x : E) :
    exact_line_search_stepsizes f x ⊆ Set.Ici (0 : ℝ) := by
  first
  | exact _root_.exact_line_search_stepsizes_subset_Ici
  | exact _root_.exact_line_search_stepsizes_subset_Ici (f := f) (x := x)
  | solve | apply _root_.exact_line_search_stepsizes_subset_Ici <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_9155286d5caf9acd29a3dc19
