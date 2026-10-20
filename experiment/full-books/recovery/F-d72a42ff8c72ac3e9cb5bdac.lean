import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_23
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d72a42ff8c72ac3e9cb5bdac



                                                                               

universe u v

section

variable {E : Type u} {ι : Type v}
variable [AddCommGroup E] [Module ℝ E]

  
                                                                                              
                                                       

                                                                     
                                                                    
                                                                                                  
                                           
                                                                                                 
                                             

                                                                                                
                                                                                                
                                                                                              
                                                                                            
                                                                                     
                                                                                                
                                                                                               
                                                                                              
                                                                 
  
recall subdifferential
recall convex_subdifferential

                                                                                         
                                                      

lemma recovered_0
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    x ∈ effective_domain F := by
  first
  | exact _root_.activeIndex_memEffectiveDomain_of_subgradient
  | exact _root_.activeIndex_memEffectiveDomain_of_subgradient (F := F) (f := f) (x := x) (i := i) (g := g) (hg := hg)
  | solve | apply _root_.activeIndex_memEffectiveDomain_of_subgradient <;> assumption
  | solve | symm; apply _root_.activeIndex_memEffectiveDomain_of_subgradient <;> assumption

#print axioms recovered_0

lemma recovered_1
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    g ∈ ∂ F(x) := by
  first
  | exact _root_.activeBranchSubgradient_mem_subdifferential
  | exact _root_.activeBranchSubgradient_mem_subdifferential (F := F) (f := f) (x := x) (hupper := hupper) (i := i) (g := g) (hg := hg)
  | solve | apply _root_.activeBranchSubgradient_mem_subdifferential <;> assumption
  | solve | symm; apply _root_.activeBranchSubgradient_mem_subdifferential <;> assumption

#print axioms recovered_1

lemma recovered_2
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  first
  | exact _root_.iUnion_activeBranchSubdifferential_subset_subdifferential
  | exact _root_.iUnion_activeBranchSubdifferential_subset_subdifferential (F := F) (f := f) (x := x) (hupper := hupper)
  | solve | apply _root_.iUnion_activeBranchSubdifferential_subset_subdifferential <;> assumption
  | solve | symm; apply _root_.iUnion_activeBranchSubdifferential_subset_subdifferential <;> assumption

#print axioms recovered_2

theorem recovered_3
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    convexHull ℝ (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  first
  | exact _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup
  | exact _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup (F := F) (f := f) (x := x) (hupper := hupper)
  | solve | apply _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup <;> assumption
  | solve | symm; apply _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup <;> assumption

#print axioms recovered_3
end



end Recovery_F_d72a42ff8c72ac3e9cb5bdac
