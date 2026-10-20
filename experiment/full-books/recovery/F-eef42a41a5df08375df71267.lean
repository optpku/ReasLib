import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_27
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import ReasLib.Analysis.Convex.SubdifferentialBounded
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eef42a41a5df08375df71267



                                                                               

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                               
                                                                                    
                                                                                 
                                                                      
                                                                                               
                        
recall effective_domain
recall is_convex_function
recall strongDualSubdifferential

end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (f : E → EReal) (X : Set E) (L : NNReal)

omit [FiniteDimensional ℝ E] in
                                                                                               
                                                                                      

lemma recovered_0 {x : E} :
    ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L ↔
      ∀ ⦃g : StrongDual ℝ E⦄, g ∈ ∂ₛf(x) → ‖g‖ ≤ L := by
  first
  | exact _root_.strongDualSubdifferential_subset_closedBall_iff_norm_le
  | exact _root_.strongDualSubdifferential_subset_closedBall_iff_norm_le (x := x)
  | solve | apply _root_.strongDualSubdifferential_subset_closedBall_iff_norm_le <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_subset_closedBall_iff_norm_le <;> assumption

#print axioms recovered_0

theorem recovered_1
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_subset : X ⊆ interior (effective_domain f))
    (hbound : ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
      x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L) :
    LipschitzOnWith L (fun x ↦ (f x).toReal) X := by
  first
  | exact _root_.lipschitzOnWith_toReal_of_subdifferential_norm_le_on
  | exact _root_.lipschitzOnWith_toReal_of_subdifferential_norm_le_on (h_ne_bot := h_ne_bot) (hf_convex := hf_convex) (hX_subset := hX_subset) (hbound := hbound)
  | solve | apply _root_.lipschitzOnWith_toReal_of_subdifferential_norm_le_on <;> assumption
  | solve | symm; apply _root_.lipschitzOnWith_toReal_of_subdifferential_norm_le_on <;> assumption

#print axioms recovered_1

lemma recovered_2
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hX_open : IsOpen X)
    (hX_subset : X ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) X) :
    ∀ ⦃x : E⦄, x ∈ X → ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L := by
  first
  | exact _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open
  | exact _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open (h_ne_bot := h_ne_bot) (hX_open := hX_open) (hX_subset := hX_subset) (hLip := hLip)
  | solve | apply _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open <;> assumption

#print axioms recovered_2

theorem recovered_3
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_open : IsOpen X) (hX_subset : X ⊆ effective_domain f) :
    LipschitzOnWith L (fun x ↦ (f x).toReal) X ↔
      ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
        x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L := by
  first
  | exact _root_.lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen
  | exact _root_.lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen (h_ne_bot := h_ne_bot) (hf_convex := hf_convex) (hX_open := hX_open) (hX_subset := hX_subset)
  | solve | apply _root_.lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen <;> assumption
  | solve | symm; apply _root_.lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen <;> assumption

#print axioms recovered_3
end



end Recovery_F_eef42a41a5df08375df71267
