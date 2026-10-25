import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_11
import ReasLib.Analysis.Convex.Separation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_053d4a3c880ca0d3e37013d6



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                                
                                                                                         
                                                                                                 
                                                                     
                                                                                                 
                                                                                                    

theorem recovered_0 {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∃ α : ℝ, p y > α ∧ ∀ x ∈ C, p x ≤ α := by
  first
  | exact _root_.strict_separation_closed_convex_point
  | exact _root_.strict_separation_closed_convex_point (C := C) (y := y) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (hy := hy)
  | solve | apply _root_.strict_separation_closed_convex_point <;> assumption
  | solve | symm; apply _root_.strict_separation_closed_convex_point <;> assumption

#print axioms recovered_0
end



end Recovery_F_053d4a3c880ca0d3e37013d6
