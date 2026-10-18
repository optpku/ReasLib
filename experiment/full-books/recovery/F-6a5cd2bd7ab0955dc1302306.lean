import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6a5cd2bd7ab0955dc1302306

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

open scoped BigOperators
open InnerProductSpace (toDualMap)
open WithLp (toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                             
                                                                                                
                                                                                             
                                                                                                  
                                                                                       
                                                                                                  
                                                        

                                                                                            
                                                                                             
                                                                                
                                                                                        
                                                                                                  
                                                                                      
                                                                
                                                                                               
                  

private def recovered_0 (S : Finset ι) (x : E) : E :=
  toLp 2 ((↑S : Set ι).indicator x.ofLp)

                                                                                           

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.support_mask") := rfl
#print axioms recovered_0
abbrev support_mask := @recovered_0

private def recovered_1 (S : Finset ι) : E :=
  toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0

                                                                                                 
                                    

example : @recovered_1 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.support_indicator") := rfl
#print axioms recovered_1
abbrev support_indicator := @recovered_1

private lemma recovered_2 {s : ℕ}
    (hs : s ≤ Fintype.card ι) {z : E} :
    z ∈ (toLp 2 '' (C_[s] : Set (ι → ℝ)) : Set E) ↔
      ∃ S : Finset ι, S.card = s ∧ ∀ i, i ∉ S → z i = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mem_sparse_image_iff_exists_card_eq_zero_off_support")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mem_sparse_image_iff_exists_card_eq_zero_off_support") (s := s) (hs := hs) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mem_sparse_image_iff_exists_card_eq_zero_off_support") <;> assumption

#print axioms recovered_2
abbrev mem_sparse_image_iff_exists_card_eq_zero_off_support := @recovered_2

private lemma recovered_3 {s : ℕ} (S : Finset ι) (hS : S.card = s) :
    support_indicator (ι := ι) S ∈
      sum_of_k_largest_constraint_set ι s := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.support_indicator_mem_constraint")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.support_indicator_mem_constraint") (s := s) (S := S) (hS := hS)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.support_indicator_mem_constraint") <;> assumption

#print axioms recovered_3
abbrev support_indicator_mem_constraint := @recovered_3

private lemma recovered_4 {s : ℕ}
    (S : Finset ι) (x : E) (hS : S.card = s) :
    S.sum (fun i ↦ |x i|) ≤ sum_k_largest_abs s x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_abs_le_sum_k_largest_abs_of_card_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_abs_le_sum_k_largest_abs_of_card_eq") (s := s) (S := S) (x := x) (hS := hS)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_abs_le_sum_k_largest_abs_of_card_eq") <;> assumption

#print axioms recovered_4
abbrev sum_abs_le_sum_k_largest_abs_of_card_eq := @recovered_4

private lemma recovered_5 (S T : Finset ι) (hcard : S.card = T.card) :
    (S \ T).card = (T \ S).card := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sdiff_card_eq_of_card_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sdiff_card_eq_of_card_eq") (S := S) (T := T) (hcard := hcard)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sdiff_card_eq_of_card_eq") <;> assumption

#print axioms recovered_5
abbrev sdiff_card_eq_of_card_eq := @recovered_5

private lemma recovered_6 (w : ι → ℝ) (S T : Finset ι)
    (hcard : (S \ T).card = (T \ S).card)
    (hle : ∀ i ∈ S \ T, ∀ j ∈ T \ S, w j ≤ w i) :
    (T \ S).sum w ≤ (S \ T).sum w := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_sdiff_le_of_pairwise_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_sdiff_le_of_pairwise_le") (w := w) (S := S) (T := T) (hcard := hcard) (hle := hle)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_sdiff_le_of_pairwise_le") <;> assumption

#print axioms recovered_6
abbrev sum_sdiff_le_of_pairwise_le := @recovered_6

private lemma recovered_7 (w : ι → ℝ) (S T : Finset ι)
    (hcard : S.card = T.card)
    (hle : ∀ i ∈ S, ∀ j, j ∉ S → w j ≤ w i) :
    T.sum w ≤ S.sum w := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_le_of_exchange_property")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_le_of_exchange_property") (w := w) (S := S) (T := T) (hcard := hcard) (hle := hle)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_le_of_exchange_property") <;> assumption

#print axioms recovered_7
abbrev sum_le_of_exchange_property := @recovered_7

private lemma recovered_8 (S : Finset ι) (x y : E)
    (hy : ∀ i, i ∉ S → y i = 0) :
    ‖y - x‖ ^ (2 : ℕ) =
      ‖y - support_mask S x‖ ^ (2 : ℕ) + ‖x - support_mask S x‖ ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_distance_sq_decomposition")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_distance_sq_decomposition") (S := S) (x := x) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_distance_sq_decomposition") <;> assumption

#print axioms recovered_8
abbrev mask_distance_sq_decomposition := @recovered_8

private lemma recovered_9 (S : Finset ι) (x : E) :
    ‖x - support_mask S x‖ ^ (2 : ℕ) =
      (∑ i : ι, |x i| ^ (2 : ℕ)) - S.sum (fun i ↦ |x i| ^ (2 : ℕ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_residual_sq_total")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_residual_sq_total") (S := S) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.mask_residual_sq_total") <;> assumption

#print axioms recovered_9
abbrev mask_residual_sq_total := @recovered_9

private lemma recovered_10 (S : Finset ι) (x : E) {i j : ι}
    (hi : i ∈ S) (hj : j ∉ S)
    (hmin :
      ‖x - support_mask S x‖ ^ (2 : ℕ) ≤
        ‖x - support_mask (insert j (S.erase i)) x‖ ^ (2 : ℕ)) :
    |x j| ≤ |x i| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_swapped_residual_sq_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_swapped_residual_sq_le") (S := S) (x := x) (i := i) (j := j) (hi := hi) (hj := hj) (hmin := hmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_swapped_residual_sq_le") <;> assumption

#print axioms recovered_10
abbrev abs_le_of_swapped_residual_sq_le := @recovered_10

private lemma recovered_11 {s : ℕ} (S : Finset ι) (x : E)
    (hScard : S.card = s)
    (hSsum : S.sum (fun k ↦ |x k|) = sum_k_largest_abs s x)
    {i j : ι} (hi : i ∈ S) (hj : j ∉ S) :
    |x j| ≤ |x i| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_top_sum_swap")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_top_sum_swap") (s := s) (S := S) (x := x) (hScard := hScard) (hSsum := hSsum) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.abs_le_of_top_sum_swap") <;> assumption

#print axioms recovered_11
abbrev abs_le_of_top_sum_swap := @recovered_11

private lemma recovered_12 {s : ℕ}
    (S : Finset ι) (x : E) (hScard : S.card = s)
    (hle : ∀ i ∈ S, ∀ j, j ∉ S → |x j| ≤ |x i|) :
    sum_k_largest_abs s x ≤ S.sum (fun i ↦ |x i|) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_k_largest_abs_le_support_sum_of_swap_condition")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_k_largest_abs_le_support_sum_of_swap_condition") (s := s) (S := S) (x := x) (hScard := hScard) (hle := hle)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71.0.sum_k_largest_abs_le_support_sum_of_swap_condition") <;> assumption

#print axioms recovered_12
abbrev sum_k_largest_abs_le_support_sum_of_swap_condition := @recovered_12

theorem recovered_13
    {s : ℕ} (hs : s ≤ Fintype.card ι) (x : E) :
    P[(toLp 2 '' (C_[s] : Set (ι → ℝ)) : Set E)] x =
      (fun S : Finset ι ↦ toLp 2 ((↑S : Set ι).indicator x.ofLp)) ''
        {S : Finset ι |
          S.card = s ∧
          S.sum (fun i ↦ |x i|) = sum_k_largest_abs s x} := by
  first
  | exact _root_.projection_mapping_sSparseVectors_eq_top_abs_coordinate_projections
  | exact _root_.projection_mapping_sSparseVectors_eq_top_abs_coordinate_projections (s := s) (hs := hs) (x := x)
  | solve | apply _root_.projection_mapping_sSparseVectors_eq_top_abs_coordinate_projections <;> assumption

#print axioms recovered_13
abbrev projection_mapping_sSparseVectors_eq_top_abs_coordinate_projections := @recovered_13
end


end


end Recovery_F_6a5cd2bd7ab0955dc1302306
