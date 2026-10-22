import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_16
import ReasLib.Analysis.InfiniteProduct
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c470a12953fc8ff335f43d38



                                                                               

open Filter
open scoped Topology

                                                                         
                                                                                      

                          
                                                                                         
                                                                     
                                                                       
                                                                                     
                                                               

                                       
                             
                                        
                                          
                                       

                                                                                             
                                                                                        

                                                                                               
                            

lemma recovered_0
    {b : ℕ → ℝ} (hb_lt_one : ∀ n, b n < 1) (m : ℕ) :
    ∏ n ∈ Finset.range m, (1 - b n) ≤ Real.exp (-∑ n ∈ Finset.range m, b n) := by
  first
  | exact _root_.prod_one_sub_le_exp_neg_sum_range
  | exact _root_.prod_one_sub_le_exp_neg_sum_range (b := b) (hb_lt_one := hb_lt_one) (m := m)
  | solve | apply _root_.prod_one_sub_le_exp_neg_sum_range <;> assumption
  | solve | symm; apply _root_.prod_one_sub_le_exp_neg_sum_range <;> assumption

#print axioms recovered_0
alias «prod_one_sub_le_exp_neg_sum_range» := recovered_0

lemma recovered_1
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ∏' n, (1 - b n) ≠ 0 := by
  first
  | exact _root_.tprod_one_sub_ne_zero_of_summable
  | exact _root_.tprod_one_sub_ne_zero_of_summable (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one) (h_summable := h_summable)
  | solve | apply _root_.tprod_one_sub_ne_zero_of_summable <;> assumption
  | solve | symm; apply _root_.tprod_one_sub_ne_zero_of_summable <;> assumption

#print axioms recovered_1
alias «tprod_one_sub_ne_zero_of_summable» := recovered_1

lemma recovered_2
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ¬ Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  first
  | exact _root_.summable_prod_one_sub_not_tendsto_zero_range
  | exact _root_.summable_prod_one_sub_not_tendsto_zero_range (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one) (h_summable := h_summable)
  | solve | apply _root_.summable_prod_one_sub_not_tendsto_zero_range <;> assumption
  | solve | symm; apply _root_.summable_prod_one_sub_not_tendsto_zero_range <;> assumption

#print axioms recovered_2
alias «summable_prod_one_sub_not_tendsto_zero_range» := recovered_2

theorem recovered_3
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  first
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable_range
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable_range (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one)
  | solve | apply _root_.prod_one_sub_tendsto_zero_iff_not_summable_range <;> assumption
  | solve | symm; apply _root_.prod_one_sub_tendsto_zero_iff_not_summable_range <;> assumption

#print axioms recovered_3
alias «prod_one_sub_tendsto_zero_iff_not_summable_range» := recovered_3

theorem recovered_4 {b : ℕ → ℝ} :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun k ↦ ∏ n ∈ Finset.range k, (1 - b n)
  change Tendsto (fun m : ℕ ↦ p (m + 1)) atTop (𝓝 0) ↔ Tendsto p atTop (𝓝 0)
  simpa only [p] using
    (show Tendsto (fun n : ℕ ↦ p (n + 1)) atTop (𝓝 0) ↔ Tendsto p atTop (𝓝 0) from
      tendsto_add_atTop_iff_nat 1)
#print axioms recovered_4
alias «tendsto_prod_one_sub_range_add_one_iff» := recovered_4

theorem recovered_5
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  first
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one)
  | solve | apply _root_.prod_one_sub_tendsto_zero_iff_not_summable <;> assumption
  | solve | symm; apply _root_.prod_one_sub_tendsto_zero_iff_not_summable <;> assumption

#print axioms recovered_5
alias «prod_one_sub_tendsto_zero_iff_not_summable» := recovered_5



end Recovery_F_c470a12953fc8ff335f43d38
