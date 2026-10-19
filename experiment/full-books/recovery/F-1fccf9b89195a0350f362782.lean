import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1fccf9b89195a0350f362782








                                                                               

universe u

open Metric
open Bornology

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                   
                                             

lemma recovered_0
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (hC_compact : IsCompact C)
    (hC_subset : C ⊆ interior (effective_domain f)) :
    ∃ R : ℝ,
      (⋃ x ∈ C, strongDualSubdifferential f x) ⊆ closedBall (0 : StrongDual ℝ E) R := by
  first
  | exact _root_.subgradient_biUnion_subset_closedBall_of_isCompact
  | exact _root_.subgradient_biUnion_subset_closedBall_of_isCompact (f := f) (C := C) (hf_proper := hf_proper) (hf_convex := hf_convex) (hC_compact := hC_compact) (hC_subset := hC_subset)
  | solve | apply _root_.subgradient_biUnion_subset_closedBall_of_isCompact <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                           
                                                                        

lemma recovered_1
    (f : E → EReal) (C : Set E) {R : ℝ}
    (hR : (⋃ x ∈ C, strongDualSubdifferential f x) ⊆ closedBall (0 : StrongDual ℝ E) R) :
    ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential f x → ‖g‖ ≤ max R 1 := by
  first
  | exact _root_.norm_le_of_mem_subgradient_biUnion_closedBall
  | exact _root_.norm_le_of_mem_subgradient_biUnion_closedBall (f := f) (C := C) (R := R) (hR := hR)
  | solve | apply _root_.norm_le_of_mem_subgradient_biUnion_closedBall <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f)
    (hC_subset : C ⊆ interior (effective_domain f))
    (hbound : SubgradientNormBoundOn f C) :
    LipschitzOnWith (Real.toNNReal hbound.L_f) (fun x ↦ (f x).toReal) C := by
  first
  | exact _root_.lipschitzOnWith_toReal_of_subgradientNormBoundOn
  | exact _root_.lipschitzOnWith_toReal_of_subgradientNormBoundOn (f := f) (C := C) (hf_proper := hf_proper) (hf_convex := hf_convex) (hC_subset := hC_subset) (hbound := hbound)
  | solve | apply _root_.lipschitzOnWith_toReal_of_subgradientNormBoundOn <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (hC_compact : IsCompact C)
    (hC_subset : C ⊆ interior (effective_domain f)) :
    ∃ L_f : ℝ, 0 < L_f ∧
      ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
        x ∈ C → g ∈ strongDualSubdifferential f x → ‖g‖ ≤ L_f := by
  first
  | exact _root_.exists_pos_subgradient_norm_bound_of_isCompact_subset_interior
  | exact _root_.exists_pos_subgradient_norm_bound_of_isCompact_subset_interior (f := f) (C := C) (hf_proper := hf_proper) (hf_convex := hf_convex) (hC_compact := hC_compact) (hC_subset := hC_subset)
  | solve | apply _root_.exists_pos_subgradient_norm_bound_of_isCompact_subset_interior <;> assumption

#print axioms recovered_3
end



end Recovery_F_1fccf9b89195a0350f362782
