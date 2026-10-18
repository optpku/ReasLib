import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_20b37977f7603fff564db89c






                                                                               

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix TwoDimensionalTV WithLp

section

variable (m n : ℕ)

                                                                                          

                                           
                                                                 
                                           
                   
                                                                                               
                                                                                                
                            
                                                                                                
                                         
                                                                

                                                                                             
                                                                                             
                                                                                   

                                                                                                  
                                                                                                 
                                                                                   
                                                                                       
                 

lemma recovered_0 (j : Fin n) (h : 0 < j.1) : j.1 - 1 < n - 1 := by
  first
  | exact _root_.sub_one_val_lt_sub_one
  | exact _root_.sub_one_val_lt_sub_one (j := j) (h := h)
  | solve | apply _root_.sub_one_val_lt_sub_one <;> assumption

#print axioms recovered_0

abbrev recovered_1 (j : Fin n) (h : 0 < j.1) : Fin (n - 1) :=
  ⟨j.1 - 1, sub_one_val_lt_sub_one n j h⟩

                                                                                     
                  

example : @recovered_1 = @_root_.pred_sub_index := rfl
#print axioms recovered_1

lemma recovered_2 (a b : ℝ) : inner ℝ a b = a * b := by
  first
  | exact _root_.real_inner_eq_mul
  | exact _root_.real_inner_eq_mul (a := a) (b := b)
  | solve | apply _root_.real_inner_eq_mul <;> assumption

#print axioms recovered_2

lemma recovered_3 (j : Fin n) :
    Fin.castLE (Nat.sub_le (n + 1) 1) j = j.castSucc := by
  first
  | exact _root_.castLE_sub_eq_castSucc
  | exact _root_.castLE_sub_eq_castSucc (j := j)
  | solve | apply _root_.castLE_sub_eq_castSucc <;> assumption

#print axioms recovered_3

lemma recovered_4 (j : Fin n) :
    (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = j.succ := by
  first
  | exact _root_.mk_add_one_eq_succ
  | exact _root_.mk_add_one_eq_succ (j := j)
  | solve | apply _root_.mk_add_one_eq_succ <;> assumption

#print axioms recovered_4

lemma recovered_5
    (x : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    (∑ j : Fin (n - 1), (x (Fin.castLE (Nat.sub_le n 1) j) - x ⟨(j : ℕ) + 1, by omega⟩) * p j) =
      ∑ j : Fin n, x j *
        ((if h : j.1 < n - 1 then p (j.castLT h) else 0) -
          (if h : 0 < j.1 then p (pred_sub_index n j h) else 0)) := by
  first
  | exact _root_.forward_difference_sum_eq_zero_padded
  | exact _root_.forward_difference_sum_eq_zero_padded (x := x) (p := p)
  | solve | apply _root_.forward_difference_sum_eq_zero_padded <;> assumption

#print axioms recovered_5

lemma recovered_6
    (x : MatrixSpace m n) (z : DualSpace m n) :
    inner ℝ (two_dimensional_total_variation_horizontal_difference x) z.fst =
      ∑ i : Fin m, ∑ j : Fin n,
        x i j *
          ((if h : j.1 < n - 1 then z.fst i (j.castLT h) else 0) -
            (if h : 0 < j.1 then z.fst i (pred_sub_index n j h) else 0)) := by
  first
  | exact _root_.horizontal_difference_inner_eq_zero_padded
  | exact _root_.horizontal_difference_inner_eq_zero_padded (x := x) (z := z)
  | solve | apply _root_.horizontal_difference_inner_eq_zero_padded <;> assumption

#print axioms recovered_6

lemma recovered_7
    (x : MatrixSpace m n) (z : DualSpace m n) :
    inner ℝ (two_dimensional_total_variation_vertical_difference x) z.snd =
      ∑ i : Fin m, ∑ j : Fin n,
        x i j *
          ((if h : i.1 < m - 1 then z.snd (i.castLT h) j else 0) -
            (if h : 0 < i.1 then z.snd (pred_sub_index m i h) j else 0)) := by
  first
  | exact _root_.vertical_difference_inner_eq_zero_padded
  | exact _root_.vertical_difference_inner_eq_zero_padded (x := x) (z := z)
  | solve | apply _root_.vertical_difference_inner_eq_zero_padded <;> assumption

#print axioms recovered_7

abbrev recovered_8 (z : DualSpace m n) : MatrixSpace m n :=
  fun i j ↦
    (if h : j.1 < n - 1 then z.fst i (j.castLT h) else 0) +
      (if h : i.1 < m - 1 then z.snd (i.castLT h) j else 0) -
      (if h : 0 < j.1 then z.fst i (pred_sub_index n j h) else 0) -
      (if h : 0 < i.1 then z.snd (pred_sub_index m i h) j else 0)

                                                                                                  
                  

example : @recovered_8 = @_root_.zero_padded_divergence := rfl
#print axioms recovered_8

lemma recovered_9
    (z : DualSpace m n) :
    Aᵀ[m, n] z = zero_padded_divergence m n z := by
  first
  | exact _root_.adjoint_eq_zero_padded_divergence
  | exact _root_.adjoint_eq_zero_padded_divergence (z := z)
  | solve | apply _root_.adjoint_eq_zero_padded_divergence <;> assumption

#print axioms recovered_9

theorem recovered_10
    (z : DualSpace m n) (i : Fin m) (j : Fin n) :
    Aᵀ[m, n] z i j =
      (if h : j.1 < n - 1 then z.fst i ⟨j.1, h⟩ else 0) +
        (if h : i.1 < m - 1 then z.snd ⟨i.1, h⟩ j else 0) -
        (if h : 0 < j.1 then z.fst i ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : 0 < i.1 then z.snd ⟨i.1 - 1, by omega⟩ j else 0) := by
  first
  | exact _root_.two_dimensional_total_variation_difference_adjoint_apply
  | exact _root_.two_dimensional_total_variation_difference_adjoint_apply (z := z) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_difference_adjoint_apply <;> assumption

#print axioms recovered_10

@[simp] theorem recovered_11
    (p : HorizontalSpace m n) (q : VerticalSpace m n) (i : Fin m) (j : Fin n) :
    Aᵀ[m, n] (toLp 2 (p, q)) i j =
      (if h : j.1 < n - 1 then p i ⟨j.1, h⟩ else 0) +
        (if h : i.1 < m - 1 then q ⟨i.1, h⟩ j else 0) -
        (if h : 0 < j.1 then p i ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ j else 0) := by
  first
  | exact _root_.two_dimensional_total_variation_difference_adjoint_toLp_apply
  | exact _root_.two_dimensional_total_variation_difference_adjoint_toLp_apply (p := p) (q := q) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_difference_adjoint_toLp_apply <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_20b37977f7603fff564db89c
