import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_68
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8fd62ef8943901b616624b0a







                                                                               

noncomputable section

open scoped InnerProduct

universe u v

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

                                                                                                
                                                                                  

                                                                                        
                                                                            
                                                                                         
                                                                            
                                                                                                
                                                                                          
                     
                                                                                               
                                                                           

                              
                                                                                            
                                                                                  
                                                                                                
                                                                                                
                                                                                        

                                                                                             
                                                                                                  
                                                                                          
                                                       

section

variable (A : V →L[ℝ] W)

local notation "G" => A ∘L A†

                                                                                                 
                                         

lemma recovered_0 (α : ℝ) (hα : 0 < α) :
    (G + α • 1).IsInvertible := by
  first
  | exact _root_.gram_shift_isInvertible_of_pos
  | exact _root_.gram_shift_isInvertible_of_pos (α := α) (hα := hα)
  | solve | apply _root_.gram_shift_isInvertible_of_pos <;> assumption
  | solve | symm; apply _root_.gram_shift_isInvertible_of_pos <;> assumption

#print axioms recovered_0

lemma recovered_1
    (hG : (G).IsInvertible) {α : ℝ} (hα : 0 ≤ α) :
    α ∈ resolventSet ℝ (-G) := by
  first
  | exact _root_.gram_neg_mem_resolventSet_of_nonneg
  | exact _root_.gram_neg_mem_resolventSet_of_nonneg (hG := hG) (α := α) (hα := hα)
  | solve | apply _root_.gram_neg_mem_resolventSet_of_nonneg <;> assumption
  | solve | symm; apply _root_.gram_neg_mem_resolventSet_of_nonneg <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hG : (G).IsInvertible) (x : V) {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (fun t : ℝ => ‖(G + t • 1).inverse (A x)‖ ^ 2)
      (-2 * inner ℝ ((G + α • 1).inverse (A x))
        ((G + α • 1).inverse ((G + α • 1).inverse (A x)))) α := by
  first
  | exact _root_.gram_shift_inverse_norm_sq_hasDerivAt
  | exact _root_.gram_shift_inverse_norm_sq_hasDerivAt (hG := hG) (x := x) (α := α) (hα := hα)
  | solve | apply _root_.gram_shift_inverse_norm_sq_hasDerivAt <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_sq_hasDerivAt <;> assumption

#print axioms recovered_2

lemma recovered_3
    (x : V) (hx : A x ≠ 0) {α : ℝ} (hα : 0 < α) :
    -2 * inner ℝ ((G + α • 1).inverse (A x))
      ((G + α • 1).inverse ((G + α • 1).inverse (A x))) < 0 := by
  first
  | exact _root_.gram_shift_inverse_norm_sq_deriv_neg
  | exact _root_.gram_shift_inverse_norm_sq_deriv_neg (x := x) (hx := hx) (α := α) (hα := hα)
  | solve | apply _root_.gram_shift_inverse_norm_sq_deriv_neg <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_sq_deriv_neg <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hG : (G).IsInvertible) (x : V) (hx : A x ≠ 0) :
    StrictAntiOn (fun α : ℝ => ‖(G + α • 1).inverse (A x)‖ ^ 2) (Set.Ici 0) := by
  first
  | exact _root_.gram_shift_inverse_norm_sq_strictAntiOn_nonneg
  | exact _root_.gram_shift_inverse_norm_sq_strictAntiOn_nonneg (hG := hG) (x := x) (hx := hx)
  | solve | apply _root_.gram_shift_inverse_norm_sq_strictAntiOn_nonneg <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_sq_strictAntiOn_nonneg <;> assumption

#print axioms recovered_4

lemma recovered_5 (x : V) (α : ℝ) (hα : 0 < α) :
    ‖(G + α • 1).inverse (A x)‖ ≤ ‖A x‖ / α := by
  first
  | exact _root_.gram_shift_inverse_norm_le_div
  | exact _root_.gram_shift_inverse_norm_le_div (x := x) (α := α) (hα := hα)
  | solve | apply _root_.gram_shift_inverse_norm_le_div <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_le_div <;> assumption

#print axioms recovered_5

lemma recovered_6 (hG : (G).IsInvertible) (x : V) :
    A (x - (A†) ((G).inverse (A x))) = 0 := by
  first
  | exact _root_.gram_inverse_candidate_apply
  | exact _root_.gram_inverse_candidate_apply (hG := hG) (x := x)
  | solve | apply _root_.gram_inverse_candidate_apply <;> assumption
  | solve | symm; apply _root_.gram_inverse_candidate_apply <;> assumption

#print axioms recovered_6

lemma recovered_7 (α : ℝ) (hα : 0 < α) (x : V) :
    A (x - (A†) ((G + α • 1).inverse (A x))) = α • ((G + α • 1).inverse (A x)) := by
  first
  | exact _root_.gram_shift_candidate_apply
  | exact _root_.gram_shift_candidate_apply (α := α) (hα := hα) (x := x)
  | solve | apply _root_.gram_shift_candidate_apply <;> assumption
  | solve | symm; apply _root_.gram_shift_candidate_apply <;> assumption

#print axioms recovered_7

lemma recovered_8
    (lam : ℝ) (hlam : 0 < lam) (x : V)
    (hlarge : lam < ‖(G).inverse (A x)‖) :
    A x ≠ 0 := by
  first
  | exact _root_.linear_image_ne_zero_of_large_inverse_norm
  | exact _root_.linear_image_ne_zero_of_large_inverse_norm (lam := lam) (hlam := hlam) (x := x) (hlarge := hlarge)
  | solve | apply _root_.linear_image_ne_zero_of_large_inverse_norm <;> assumption
  | solve | symm; apply _root_.linear_image_ne_zero_of_large_inverse_norm <;> assumption

#print axioms recovered_8

lemma recovered_9
    (lam : ℝ) (x : V) (hlam : 0 < lam) {α : ℝ}
    (hlarge : ‖A x‖ / lam < α) :
    ‖(G + α • 1).inverse (A x)‖ ^ 2 < lam ^ 2 := by
  first
  | exact _root_.gram_shift_inverse_norm_sq_lt_sq_of_large_shift
  | exact _root_.gram_shift_inverse_norm_sq_lt_sq_of_large_shift (lam := lam) (x := x) (hlam := hlam) (α := α) (hlarge := hlarge)
  | solve | apply _root_.gram_shift_inverse_norm_sq_lt_sq_of_large_shift <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_sq_lt_sq_of_large_shift <;> assumption

#print axioms recovered_9

lemma recovered_10
    (hG : (G).IsInvertible)
    (lam : ℝ) (x : V) (hx : A x ≠ 0)
    (h0 : lam ^ 2 < ‖(G).inverse (A x)‖ ^ 2)
    {R : ℝ} (hR : 0 < R)
    (hRlt : ‖(G + R • 1).inverse (A x)‖ ^ 2 < lam ^ 2) :
    ∃! α : ℝ,
      0 < α ∧
        ‖(G + α • 1).inverse (A x)‖ ^ 2 = lam ^ 2 := by
  first
  | exact _root_.gram_shift_inverse_norm_sq_root_exists_unique
  | exact _root_.gram_shift_inverse_norm_sq_root_exists_unique (hG := hG) (lam := lam) (x := x) (hx := hx) (h0 := h0) (R := R) (hR := hR) (hRlt := hRlt)
  | solve | apply _root_.gram_shift_inverse_norm_sq_root_exists_unique <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_sq_root_exists_unique <;> assumption

#print axioms recovered_10

lemma recovered_11
    (lam : ℝ) (hlam : 0 < lam) (x : V) (α : ℝ) :
    ‖(G + α • 1).inverse (A x)‖ = lam ↔
      ‖(G + α • 1).inverse (A x)‖ ^ 2 = lam ^ 2 := by
  first
  | exact _root_.gram_shift_inverse_norm_eq_iff_sq_eq
  | exact _root_.gram_shift_inverse_norm_eq_iff_sq_eq (lam := lam) (hlam := hlam) (x := x) (α := α)
  | solve | apply _root_.gram_shift_inverse_norm_eq_iff_sq_eq <;> assumption
  | solve | symm; apply _root_.gram_shift_inverse_norm_eq_iff_sq_eq <;> assumption

#print axioms recovered_11

theorem recovered_12
    (hG : (G).IsInvertible)
    (lam : ℝ) (hlam : 0 < lam) (x : V)
    (hlarge : lam < ‖(G).inverse (A x)‖) :
    ∃! α : ℝ,
      0 < α ∧
        ‖(G + α • 1).inverse (A x)‖ = lam := by
  first
  | exact _root_.existsUnique_linear_image_norm_prox_shift
  | exact _root_.existsUnique_linear_image_norm_prox_shift (hG := hG) (lam := lam) (hlam := hlam) (x := x) (hlarge := hlarge)
  | solve | apply _root_.existsUnique_linear_image_norm_prox_shift <;> assumption
  | solve | symm; apply _root_.existsUnique_linear_image_norm_prox_shift <;> assumption

#print axioms recovered_12

theorem recovered_13
    (hG : (G).IsInvertible)
    (lam : ℝ) (x : V)
    (hsmall : ‖(G).inverse (A x)‖ ≤ lam) :
    prox[norm_penalty lam ∘ A] x =
      {x - (A†) ((G).inverse (A x))} := by
  first
  | exact _root_.prox_linear_image_norm_eq_singleton_of_le
  | exact _root_.prox_linear_image_norm_eq_singleton_of_le (hG := hG) (lam := lam) (x := x) (hsmall := hsmall)
  | solve | apply _root_.prox_linear_image_norm_eq_singleton_of_le <;> assumption
  | solve | symm; apply _root_.prox_linear_image_norm_eq_singleton_of_le <;> assumption

#print axioms recovered_13

theorem recovered_14
    (lam : ℝ) (x : V) (α : ℝ)
    (hα : 0 < α)
    (hroot : ‖(G + α • 1).inverse (A x)‖ = lam) :
    prox[norm_penalty lam ∘ A] x =
      {x - (A†) ((G + α • 1).inverse (A x))} := by
  first
  | exact _root_.prox_linear_image_norm_eq_singleton_of_shift
  | exact _root_.prox_linear_image_norm_eq_singleton_of_shift (lam := lam) (x := x) (α := α) (hα := hα) (hroot := hroot)
  | solve | apply _root_.prox_linear_image_norm_eq_singleton_of_shift <;> assumption
  | solve | symm; apply _root_.prox_linear_image_norm_eq_singleton_of_shift <;> assumption

#print axioms recovered_14
end

end


end


end Recovery_F_8fd62ef8943901b616624b0a
