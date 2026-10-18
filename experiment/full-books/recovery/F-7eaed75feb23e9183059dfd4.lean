import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7eaed75feb23e9183059dfd4




                                                                               

open scoped BigOperators Matrix

noncomputable section

section

variable {m n : ℕ}

local notation "Mmn" => Matrix (Fin m) (Fin n) ℝ
local notation "Hmn" => Matrix (Fin m) (Fin (n - 1)) ℝ
local notation "Vmn" => Matrix (Fin (m - 1)) (Fin n) ℝ
local notation "TVSpace" => WithLp 2 (Hmn × Vmn)

                                                                                       
                                                                                           
                                 

                                                                                             
                        
                                                                                              
                                                                                            
                                                                                                 
                                  
                                                                 
                                                                                            
                                                                                              
          
                                                                                                   
                                                    

                                                                                
                                                                                              
                             

                                                                         

local instance recovered_0 : NormedAddCommGroup Mmn :=
  Matrix.frobeniusNormedAddCommGroup

                                                                                  

example : @recovered_0 = @_root_.instProposition126NormedAddCommGroupMatrix := rfl
#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ Mmn :=
  Matrix.frobeniusNormedSpace

                                                                                   

example : @recovered_1 = @_root_.instProposition126NormedSpaceMatrix := rfl
#print axioms recovered_1

local instance recovered_2 : NormedAddCommGroup Hmn :=
  Matrix.frobeniusNormedAddCommGroup

                                                                                          
                  

example : @recovered_2 = @_root_.instProposition126NormedAddCommGroupHorizontalMatrix := rfl
#print axioms recovered_2

local instance recovered_3 : NormedSpace ℝ Hmn :=
  Matrix.frobeniusNormedSpace

                                                                                 

example : @recovered_3 = @_root_.instProposition126NormedSpaceHorizontalMatrix := rfl
#print axioms recovered_3

local instance recovered_4 : NormedAddCommGroup Vmn :=
  Matrix.frobeniusNormedAddCommGroup

                                                                                        
                  

example : @recovered_4 = @_root_.instProposition126NormedAddCommGroupVerticalMatrix := rfl
#print axioms recovered_4

local instance recovered_5 : NormedSpace ℝ Vmn :=
  Matrix.frobeniusNormedSpace

                                                                                                   
                              

example : @recovered_5 = @_root_.instProposition126NormedSpaceVerticalMatrix := rfl
#print axioms recovered_5

local instance recovered_6 : NormedAddCommGroup TVSpace :=
  inferInstance

                                                                                               
                                         

example : @recovered_6 = @_root_.instProposition126NormedAddCommGroupTVSpace := rfl
#print axioms recovered_6

local instance recovered_7 : NormedSpace ℝ TVSpace :=
  inferInstance

                                                                                        
            

example : @recovered_7 = @_root_.instProposition126NormedSpaceTVSpace := rfl
#print axioms recovered_7

local instance recovered_8 :
    IsTopologicalAddGroup TVSpace :=
  Topology.IsInducing.topologicalAddGroup
    (WithLp.addEquiv (2 : ENNReal) (Hmn × Vmn))
    (WithLp.homeomorphProd (2 : ENNReal) Hmn Vmn).isInducing

                                                                                     

example : @recovered_8 = @_root_.instProposition126IsTopologicalAddGroupTVSpace := rfl
#print axioms recovered_8

local instance recovered_9 : ContinuousSMul ℝ TVSpace :=
  ContinuousSMul.induced (WithLp.linearEquiv (2 : ENNReal) ℝ (Hmn × Vmn))

                                                                                               

example : @recovered_9 = @_root_.instProposition126ContinuousSMulTVSpace := rfl
#print axioms recovered_9

local instance recovered_10 : Norm (Mmn →L[ℝ] TVSpace) :=
  ContinuousLinearMap.hasOpNorm

                                                                                                 
                              

example : @recovered_10 = @_root_.instProposition126NormContinuousLinearMap := rfl
#print axioms recovered_10

lemma recovered_11
    (x : Mmn) :
    ‖x‖ ^ (2 : ℕ) = ∑ i, ∑ j, x i j ^ (2 : ℕ) := by
  first
  | exact _root_.matrix_frobenius_norm_sq_eq_sum_sq
  | exact _root_.matrix_frobenius_norm_sq_eq_sum_sq (x := x)
  | solve | apply _root_.matrix_frobenius_norm_sq_eq_sum_sq <;> assumption

#print axioms recovered_11

lemma recovered_12
    (x : Hmn) :
    ‖x‖ ^ (2 : ℕ) = ∑ i, ∑ j, x i j ^ (2 : ℕ) := by
  first
  | exact _root_.horizontal_matrix_frobenius_norm_sq_eq_sum_sq
  | exact _root_.horizontal_matrix_frobenius_norm_sq_eq_sum_sq (x := x)
  | solve | apply _root_.horizontal_matrix_frobenius_norm_sq_eq_sum_sq <;> assumption

#print axioms recovered_12

lemma recovered_13
    (x : Vmn) :
    ‖x‖ ^ (2 : ℕ) = ∑ i, ∑ j, x i j ^ (2 : ℕ) := by
  first
  | exact _root_.vertical_matrix_frobenius_norm_sq_eq_sum_sq
  | exact _root_.vertical_matrix_frobenius_norm_sq_eq_sum_sq (x := x)
  | solve | apply _root_.vertical_matrix_frobenius_norm_sq_eq_sum_sq <;> assumption

#print axioms recovered_13

lemma recovered_14 (a b : ℝ) :
    (a - b) ^ (2 : ℕ) ≤ 2 * (a ^ (2 : ℕ) + b ^ (2 : ℕ)) := by
  first
  | exact _root_.sq_sub_le_two_mul_add_sq
  | exact _root_.sq_sub_le_two_mul_add_sq (a := a) (b := b)
  | solve | apply _root_.sq_sub_le_two_mul_add_sq <;> assumption

#print axioms recovered_14

lemma recovered_15 {k : ℕ} (j : Fin k) :
    Fin.castLE (Nat.sub_le (k + 1) 1) j = j.castSucc := by
  first
  | exact _root_.fin_castLE_sub_one_eq_castSucc
  | exact _root_.fin_castLE_sub_one_eq_castSucc (k := k) (j := j)
  | solve | apply _root_.fin_castLE_sub_one_eq_castSucc <;> assumption

#print axioms recovered_15

lemma recovered_16 {k : ℕ} (j : Fin k) :
    (⟨(j : ℕ) + 1, by omega⟩ : Fin (k + 1)) = j.succ := by
  first
  | exact _root_.fin_add_one_eq_succ
  | exact _root_.fin_add_one_eq_succ (k := k) (j := j)
  | solve | apply _root_.fin_add_one_eq_succ <;> assumption

#print axioms recovered_16

lemma recovered_17
    (x : Mmn) :
    ‖A[m, n] x‖ ^ (2 : ℕ) =
      (∑ i : Fin m, ∑ j : Fin (n - 1),
        (x i (Fin.castLE (Nat.sub_le n 1) j) - x i ⟨(j : ℕ) + 1, by omega⟩) ^ (2 : ℕ)) +
      (∑ i : Fin (m - 1), ∑ j : Fin n,
        (x (Fin.castLE (Nat.sub_le m 1) i) j - x ⟨(i : ℕ) + 1, by omega⟩ j) ^ (2 : ℕ)) := by
  first
  | exact _root_.two_dimensional_total_variation_difference_norm_sq_eq_edge_sums
  | exact _root_.two_dimensional_total_variation_difference_norm_sq_eq_edge_sums (x := x)
  | solve | apply _root_.two_dimensional_total_variation_difference_norm_sq_eq_edge_sums <;> assumption

#print axioms recovered_17

lemma recovered_18
    (x : Mmn) :
    (∑ i : Fin m, ∑ j : Fin (n - 1),
      2 * (x i (Fin.castLE (Nat.sub_le n 1) j) ^ (2 : ℕ) +
        x i ⟨(j : ℕ) + 1, by omega⟩ ^ (2 : ℕ))) ≤
      4 * ∑ i : Fin m, ∑ j : Fin n, x i j ^ (2 : ℕ) := by
  first
  | exact _root_.horizontal_edge_square_sum_le_four_mul_frobenius_sq
  | exact _root_.horizontal_edge_square_sum_le_four_mul_frobenius_sq (x := x)
  | solve | apply _root_.horizontal_edge_square_sum_le_four_mul_frobenius_sq <;> assumption

#print axioms recovered_18

lemma recovered_19
    (x : Mmn) :
    (∑ i : Fin (m - 1), ∑ j : Fin n,
      2 * (x (Fin.castLE (Nat.sub_le m 1) i) j ^ (2 : ℕ) +
        x ⟨(i : ℕ) + 1, by omega⟩ j ^ (2 : ℕ))) ≤
      4 * ∑ i : Fin m, ∑ j : Fin n, x i j ^ (2 : ℕ) := by
  first
  | exact _root_.vertical_edge_square_sum_le_four_mul_frobenius_sq
  | exact _root_.vertical_edge_square_sum_le_four_mul_frobenius_sq (x := x)
  | solve | apply _root_.vertical_edge_square_sum_le_four_mul_frobenius_sq <;> assumption

#print axioms recovered_19

theorem recovered_20
    (x : Mmn) :
    ‖A[m, n] x‖ ^ (2 : ℕ) ≤ 8 * ‖x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.two_dimensional_total_variation_difference_norm_sq_le_eight_mul_norm_sq
  | exact _root_.two_dimensional_total_variation_difference_norm_sq_le_eight_mul_norm_sq (x := x)
  | solve | apply _root_.two_dimensional_total_variation_difference_norm_sq_le_eight_mul_norm_sq <;> assumption

#print axioms recovered_20

theorem recovered_21 :
    ‖(A[m, n]).toContinuousLinearMap‖ ^ (2 : ℕ) ≤
      8 := by
  first
  | exact _root_.two_dimensional_total_variation_difference_opNorm_sq_le_eight
  | solve | apply _root_.two_dimensional_total_variation_difference_opNorm_sq_le_eight <;> assumption

#print axioms recovered_21
end


end


end Recovery_F_7eaed75feb23e9183059dfd4
