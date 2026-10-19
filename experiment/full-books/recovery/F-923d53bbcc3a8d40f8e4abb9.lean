import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_923d53bbcc3a8d40f8e4abb9




                                                                               

noncomputable section

open scoped BigOperators

section

                                                                                               
                                                                                               
                                                                                                
                                                                                               
                                                                                                
                                                                                               
                                                                                                
                                          
                                                                                                
                                                                                             
                                                        

variable (a b : ℕ → ℝ) (A : ℝ) (p : ℕ)

variable (hp : 1 ≤ p)
variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable
  (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1)) * b k +
        (A / 2) *
          (conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1))) ^ (2 : ℕ))
variable (ha_le_b : ∀ k : ℕ, a k ≤ b k)

                                                                                       
                                                 

lemma recovered_0 (hp : 1 ≤ p) (n : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize (n + 2 * (p - 1)) =
      2 / (n + 2 * p : ℝ) := by
  first
  | exact _root_.shifted_conditional_gradient_stepsize_eq
  | exact _root_.shifted_conditional_gradient_stepsize_eq (hp := hp) (n := n)
  | solve | apply _root_.shifted_conditional_gradient_stepsize_eq <;> assumption

#print axioms recovered_0

lemma recovered_1 (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) :
    0 ≤ max A ((((p - 1 : ℕ) : ℝ) * a 0)) := by
  first
  | exact _root_.scalar_recurrence_control_nonneg
  | exact _root_.scalar_recurrence_control_nonneg (ha_nonneg := ha_nonneg)
  | solve | apply _root_.scalar_recurrence_control_nonneg <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1)) * b k +
          (A / 2) *
            (conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1))) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ) :
    (((n + 2 * p - 1 : ℕ) : ℝ) * (((n + 2 * p : ℕ) : ℝ)) * a (n + 1)) ≤
      (((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ)) * a n +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) := by
  first
  | exact _root_.weighted_scalar_recurrence_step
  | exact _root_.weighted_scalar_recurrence_step (hp := hp) (ha_nonneg := ha_nonneg) (hstep := hstep) (ha_le_b := ha_le_b) (n := n)
  | solve | apply _root_.weighted_scalar_recurrence_step <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1)) * b k +
          (A / 2) *
            (conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1))) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ) :
    ((((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ))) * a n) ≤
      ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * n := by
  first
  | exact _root_.weighted_scalar_recurrence_bound
  | exact _root_.weighted_scalar_recurrence_bound (hp := hp) (ha_nonneg := ha_nonneg) (hstep := hstep) (ha_le_b := ha_le_b) (n := n)
  | solve | apply _root_.weighted_scalar_recurrence_bound <;> assumption

#print axioms recovered_3
include hp ha_nonneg hstep ha_le_b

                                                             
                                                    
                                                                                                
                  
                                                                                   
                                                                     
                                                                                             
                     
                                                   

theorem recovered_4
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤
      (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
        (((k + 2 * p - 2 : ℕ) : ℝ)) := by
  first
  | exact _root_.scalar_recurrence_le_sublinear_bound_of_conditional_gradient_stepsize
  | exact _root_.scalar_recurrence_le_sublinear_bound_of_conditional_gradient_stepsize (k := k) (hk := hk)
  | solve | apply _root_.scalar_recurrence_le_sublinear_bound_of_conditional_gradient_stepsize <;> assumption

#print axioms recovered_4
include hp

                                                                                                
                                                                                                 
                                                                                                 
                            
omit ha_nonneg ha_le_b in
                                                                                          
                                                                                     

lemma recovered_5
    (j k : ℕ) (hjk : j ≤ k) :
    a (k + 1) +
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      a j +
        (A / 2) *
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ)) := by
  first
  | exact _root_.shifted_scalar_recurrence_interval_sum
  | exact _root_.shifted_scalar_recurrence_interval_sum (j := j) (k := k) (hjk := hjk)
  | solve | apply _root_.shifted_scalar_recurrence_interval_sum <;> assumption

#print axioms recovered_5
omit ha_nonneg hstep ha_le_b in
                                                                                         
                                                                  

lemma recovered_6
    (j k : ℕ) (hjk : j ≤ k) :
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ 1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ)) ≤
      1 / (j + 2 * p - 1 : ℝ) - 1 / (k + 2 * p : ℝ) := by
  first
  | exact _root_.shifted_reciprocal_square_sum_le
  | exact _root_.shifted_reciprocal_square_sum_le (j := j) (k := k) (hjk := hjk)
  | solve | apply _root_.shifted_reciprocal_square_sum_le <;> assumption

#print axioms recovered_6

lemma recovered_7
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      (4 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) / (j + 2 * p - 2 : ℝ) := by
  first
  | exact _root_.tail_weighted_sum_le_four_control_div
  | exact _root_.tail_weighted_sum_le_four_control_div (j := j) (k := k) (hj := hj) (hjk := hjk)
  | solve | apply _root_.tail_weighted_sum_le_four_control_div <;> assumption

#print axioms recovered_7
omit ha_nonneg hstep ha_le_b in
                                                                                   
                                                                                             
                                                                   

lemma recovered_8
    (j k : ℕ) (hjk : j ≤ k) :
    2 * ((k + 1 - j : ℕ) : ℝ) / (k + 2 * p : ℝ) ≤
      Finset.sum (Finset.range (k + 1 - j)) (fun m ↦ 2 / (j + m + 2 * p : ℝ)) := by
  first
  | exact _root_.shifted_stepsize_sum_lower
  | exact _root_.shifted_stepsize_sum_lower (j := j) (k := k) (hjk := hjk)
  | solve | apply _root_.shifted_stepsize_sum_lower <;> assumption

#print axioms recovered_8

lemma recovered_9
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∃ m ∈ Finset.range (k + 1 - j),
      b (j + m) ≤
        (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (k + 2 * p : ℝ)) /
          ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))) := by
  first
  | exact _root_.exists_interval_index_le_tail_bound
  | exact _root_.exists_interval_index_le_tail_bound (j := j) (k := k) (hj := hj) (hjk := hjk)
  | solve | apply _root_.exists_interval_index_le_tail_bound <;> assumption

#print axioms recovered_9
omit ha_nonneg hstep ha_le_b in
                                                                                              
                                                

lemma recovered_10
    {k : ℕ} (hk : 3 ≤ k) :
    let j := k / 2 + 2
    ((k + 2 * p : ℕ) : ℝ) /
        ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))) ≤
      4 / (((k - 2 : ℕ) : ℝ)) := by
  first
  | exact _root_.half_tail_ratio_le_four_div
  | exact _root_.half_tail_ratio_le_four_div (k := k) (hk := hk)
  | solve | apply _root_.half_tail_ratio_le_four_div <;> assumption

#print axioms recovered_10
include ha_nonneg hstep ha_le_b

                                                                                
                               
                                                                                               
                        

theorem recovered_11
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ n ∈ Set.Icc (k / 2 + 2) k,
      b n ≤
        (8 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
          (((k - 2 : ℕ) : ℝ)) := by
  first
  | exact _root_.exists_half_tail_index_le_sublinear_bound
  | exact _root_.exists_half_tail_index_le_sublinear_bound (k := k) (hk := hk)
  | solve | apply _root_.exists_half_tail_index_le_sublinear_bound <;> assumption

#print axioms recovered_11
end

end



end Recovery_F_923d53bbcc3a8d40f8e4abb9
