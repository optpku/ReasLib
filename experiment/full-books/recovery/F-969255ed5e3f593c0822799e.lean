import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.proposition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import ReasLib.Analysis.Convex.ExtendedIndicator
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_969255ed5e3f593c0822799e




                                                                               

open Set

universe u

                                                                                              
                                                                                        

theorem recovered_0 {α : Type u} (C : Set α) :
    realEpigraph (δ_ C) = C ×ˢ Ici (0 : ℝ) := by
  first
  | exact _root_.extendedIndicator_real_epigraph_eq
  | exact _root_.extendedIndicator_real_epigraph_eq (α := α) (C := C)
  | solve | apply _root_.extendedIndicator_real_epigraph_eq <;> assumption
  | solve | symm; apply _root_.extendedIndicator_real_epigraph_eq <;> assumption

#print axioms recovered_0
section

variable {α : Type u} [TopologicalSpace α]

                                                                                      
                                                                                         
                                                                                             
                                

theorem recovered_1 (C : Set α) :
    IsClosed (realEpigraph (δ_ C)) ↔ IsClosed C := by
  first
  | exact _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed
  | exact _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed (C := C)
  | solve | apply _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed <;> assumption
  | solve | symm; apply _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed <;> assumption

#print axioms recovered_1
end



end Recovery_F_969255ed5e3f593c0822799e
