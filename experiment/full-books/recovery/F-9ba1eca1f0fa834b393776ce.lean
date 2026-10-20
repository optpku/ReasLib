import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9ba1eca1f0fa834b393776ce




                                                                               

universe u

variable {E : Type u} [TopologicalSpace E]

                                                                                                  
                                                                 
                                                               
                                                                                          
                                                                                                
                        

theorem recovered_0 (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (hC : IsCompact C)
    (hCdom : (C ∩ effective_domain f).Nonempty) :
    ∃ x ∈ C ∩ effective_domain f, IsMinOn f C x := by
  first
  | exact _root_.exists_isMinOn_on_compact
  | exact _root_.exists_isMinOn_on_compact (f := f) (C := C) (h_lsc := h_lsc) (hC := hC) (hCdom := hCdom)
  | solve | apply _root_.exists_isMinOn_on_compact <;> assumption
  | solve | symm; apply _root_.exists_isMinOn_on_compact <;> assumption

#print axioms recovered_0

theorem recovered_1 (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (h_ne_bot : ∀ x ∈ C, f x ≠ ⊥)
    (hC : IsCompact C) :
    ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x := by
  first
  | exact _root_.exists_real_lower_bound_on_compact
  | exact _root_.exists_real_lower_bound_on_compact (f := f) (C := C) (h_lsc := h_lsc) (h_ne_bot := h_ne_bot) (hC := hC)
  | solve | apply _root_.exists_real_lower_bound_on_compact <;> assumption
  | solve | symm; apply _root_.exists_real_lower_bound_on_compact <;> assumption

#print axioms recovered_1
section

variable {E : Type u} [PseudoMetricSpace E] [ProperSpace E]

                                                                                                
                                                                                            
                                                                                                
          
                                                                                               
                                                                                             
                                  

theorem recovered_2 (f : E → EReal)
    (hproper : IsProperExtendedRealFunction f) (h_lsc : LowerSemicontinuous f)
    (hlevel : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)}) :
    ∃ x ∈ effective_domain f, IsMinOn f Set.univ x := by
  first
  | exact _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets
  | exact _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets (f := f) (hproper := hproper) (h_lsc := h_lsc) (hlevel := hlevel)
  | solve | apply _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets <;> assumption
  | solve | symm; apply _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets <;> assumption

#print axioms recovered_2
end



end Recovery_F_9ba1eca1f0fa834b393776ce
