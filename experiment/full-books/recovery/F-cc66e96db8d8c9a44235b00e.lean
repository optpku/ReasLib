import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.DistancePotential
import ReasLib.Analysis.Convex.Separation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cc66e96db8d8c9a44235b00e





                                                                               

universe u

open InnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                   
                                                                                                 
                                                                                      

                                                                                             
                                                                                                 
                                                                                              
           
                                                                                     
              

lemma recovered_0
    (C : Set E) {y : E} (hy : y ∈ C) :
    euclidean_distance_potential C y = ‖y‖ ^ 2 / 2 := by
  first
  | exact _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem
  | exact _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem (C := C) (y := y) (hy := hy)
  | solve | apply _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem <;> assumption
  | solve | symm; apply _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem <;> assumption

#print axioms recovered_0
alias «euclideanDistancePotential_eq_halfNormSq_div_two_of_mem» := recovered_0

lemma recovered_1
    (C : Set E) {y : E} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ u : E, ∃ α : ℝ, (∀ c ∈ C, inner ℝ c u < α) ∧ α < inner ℝ y u := by
  first
  | exact _root_.existsStrictSeparatingInner
  | exact _root_.existsStrictSeparatingInner (C := C) (y := y) (hC_closed := hC_closed) (hC_convex := hC_convex) (hy := hy)
  | solve | apply _root_.existsStrictSeparatingInner <;> assumption
  | solve | symm; apply _root_.existsStrictSeparatingInner <;> assumption

#print axioms recovered_1
alias «existsStrictSeparatingInner» := recovered_1

lemma recovered_2
    (C : Set E) (hC_nonempty : C.Nonempty) (u : E) (α t : ℝ)
    (huC : ∀ c ∈ C, inner ℝ c u < α) (ht : 0 ≤ t) :
    euclidean_distance_potential C (t • u) ≤ t * α := by
  first
  | exact _root_.euclideanDistancePotential_smul_le_of_strictUpperBound
  | exact _root_.euclideanDistancePotential_smul_le_of_strictUpperBound (C := C) (hC_nonempty := hC_nonempty) (u := u) (α := α) (t := t) (huC := huC) (ht := ht)
  | solve | apply _root_.euclideanDistancePotential_smul_le_of_strictUpperBound <;> assumption
  | solve | symm; apply _root_.euclideanDistancePotential_smul_le_of_strictUpperBound <;> assumption

#print axioms recovered_2
alias «euclideanDistancePotential_smul_le_of_strictUpperBound» := recovered_2

theorem recovered_3
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    ((fun x ↦ (euclidean_distance_potential C x : EReal))∗) =
      fun y ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  funext y
  by_cases hy : y ∈ C
  ·                                                                                  
    rw [conjugate_function_primal_apply, conjugate_function_apply, extendedIndicator_of_mem hy]
    simp only [add_zero]
    apply le_antisymm
    · refine sSup_le ?_
      intro z hz
      rcases hz with ⟨x, rfl⟩
                                                                            
      have hreal : inner ℝ y x - euclidean_distance_potential C x ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
        have hpot := affineValue_le_potential C x y hy
        nlinarith
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        (show (((inner ℝ y x - euclidean_distance_potential C x : ℝ) : EReal)) ≤
            (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) from by
          exact_mod_cast hreal)
    ·                                                                      
      have hyReal :
          (1 / 2 : ℝ) * ‖y‖ ^ 2 = inner ℝ y y - euclidean_distance_potential C y := by
        rw [real_inner_self_eq_norm_sq, euclideanDistancePotential_eq_halfNormSq_div_two_of_mem C hy]
        ring
      have hyEReal :
          ((((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) =
            (((InnerProductSpace.toDualMap ℝ E y y : ℝ) : EReal) -
              (euclidean_distance_potential C y : EReal)) := by
        exact_mod_cast hyReal
      rw [hyEReal]
      exact le_sSup ⟨y, rfl⟩
  ·                                                                                        
    obtain ⟨u, α, huC, huy⟩ := existsStrictSeparatingInner C hC_closed hC_convex hy
    rw [conjugate_function_primal_apply, conjugate_function_apply, extendedIndicator_of_not_mem hy]
    rw [EReal.coe_add_top]
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    let gap : ℝ := inner ℝ y u - α
    have hgap : 0 < gap := by
      dsimp [gap]
      linarith
                                                                                               
    obtain ⟨n, hn⟩ := exists_nat_gt (r / gap)
    have hlarge : r < (n : ℝ) * gap := by
      have hmul : (r / gap) * gap < (n : ℝ) * gap := by
        exact mul_lt_mul_of_pos_right hn hgap
      have hgap_ne : gap ≠ 0 := ne_of_gt hgap
      simpa [div_eq_mul_inv, mul_assoc, hgap_ne] using hmul
    have hscaled :
        euclidean_distance_potential C ((n : ℝ) • u) ≤ (n : ℝ) * α :=
      euclideanDistancePotential_smul_le_of_strictUpperBound C hC_nonempty u α (n : ℝ) huC
        (by positivity)
    have hwitness :
        ((((n : ℝ) * gap : ℝ) : EReal)) ≤
          (((InnerProductSpace.toDualMap ℝ E y) ((n : ℝ) • u) : EReal) -
            (euclidean_distance_potential C ((n : ℝ) • u) : EReal)) := by
                                                                                            
      have hreal :
          (n : ℝ) * gap ≤
            inner ℝ y ((n : ℝ) • u) - euclidean_distance_potential C ((n : ℝ) • u) := by
        have hsub :
            inner ℝ y ((n : ℝ) • u) - (n : ℝ) * α ≤
              inner ℝ y ((n : ℝ) • u) - euclidean_distance_potential C ((n : ℝ) • u) :=
          sub_le_sub_left hscaled _
        have hleft :
            (n : ℝ) * gap = inner ℝ y ((n : ℝ) • u) - (n : ℝ) * α := by
          dsimp [gap]
          rw [real_inner_smul_right]
          ring
        rw [hleft]
        exact hsub
      have hrealEReal :
          ((((n : ℝ) * gap : ℝ) : EReal)) ≤
            (((inner ℝ y ((n : ℝ) • u) -
                euclidean_distance_potential C ((n : ℝ) • u) : ℝ) : EReal)) := by
        exact_mod_cast hreal
      simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_smul_right] using hrealEReal
    exact lt_of_lt_of_le
      (by exact_mod_cast hlarge)
      (le_trans hwitness (le_sSup ⟨(n : ℝ) • u, rfl⟩))
#print axioms recovered_3
alias «conjugate_function_quadratic_distance_eq_half_squared_norm_add_extendedIndicator» := recovered_3

theorem recovered_4
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (y : E) :
    ((fun x ↦ (euclidean_distance_potential C x : EReal))∗) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  simpa using congrArg (fun f : E → EReal ↦ f y)
    (conjugate_function_quadratic_distance_eq_half_squared_norm_add_extendedIndicator
      C hC_nonempty hC_closed hC_convex)
#print axioms recovered_4
alias «conjugate_function_quadratic_distance_apply_eq_half_squared_norm_add_extendedIndicator» := recovered_4
end



end Recovery_F_cc66e96db8d8c9a44235b00e
