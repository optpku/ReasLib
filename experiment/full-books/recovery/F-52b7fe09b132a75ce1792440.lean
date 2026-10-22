import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_15
import ReasLib.Analysis.Series.SquareTail
import ReasLib.Analysis.SumIntegralComparisons
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_52b7fe09b132a75ce1792440



                                                                               

                                                                                                 
                                                                                  

                                        
                                                                                  
                                                                                 
                                                                                         
                                                                          

                                                                                                   
                                                                                                 
                                                                                                 
                                            

                                                                                                  
                                                               

lemma recovered_0
    {a : ℕ → ℝ} {ε : ℝ}
    (hfinite :
      ¬ Set.Infinite
        {k : ℕ |
          0 < k ∧
            ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
              ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)}) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) := by
  first
  | exact _root_.eventually_tail_sq_lt_of_not_infinite
  | exact _root_.eventually_tail_sq_lt_of_not_infinite (a := a) (ε := ε) (hfinite := hfinite)
  | solve | apply _root_.eventually_tail_sq_lt_of_not_infinite <;> assumption
  | solve | symm; apply _root_.eventually_tail_sq_lt_of_not_infinite <;> assumption

#print axioms recovered_0

lemma recovered_1 {a : ℕ → ℝ} (k n : ℕ) : 0 ≤ (a (n + k)) ^ 2 := by
  first
  | exact _root_.sq_nonneg
  | exact _root_.sq_nonneg (a := a) (k := k) (n := n)
  | solve | apply _root_.sq_nonneg <;> assumption
  | solve | symm; apply _root_.sq_nonneg <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (_hr : 0 ≤ r)
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r) :
    ∑' n : ℕ, (a (n + k)) ^ 2 < r := by
  first
  | exact _root_.real_tail_sq_lt_of_ennreal_tail_sq_lt
  | exact _root_.real_tail_sq_lt_of_ennreal_tail_sq_lt (a := a) (k := k) (r := r) (_hr := _hr) (htail := htail)
  | solve | apply _root_.real_tail_sq_lt_of_ennreal_tail_sq_lt <;> assumption
  | solve | symm; apply _root_.real_tail_sq_lt_of_ennreal_tail_sq_lt <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r) :
    Summable (fun n ↦ (a (n + k)) ^ 2) := by
  first
  | exact _root_.summable_shifted_sq_of_ennreal_tail_lt
  | exact _root_.summable_shifted_sq_of_ennreal_tail_lt (a := a) (k := k) (r := r) (htail := htail)
  | solve | apply _root_.summable_shifted_sq_of_ennreal_tail_lt <;> assumption
  | solve | symm; apply _root_.summable_shifted_sq_of_ennreal_tail_lt <;> assumption

#print axioms recovered_3

lemma recovered_4
    {δ : ℝ} (hδ : 0 < δ) {K n : ℕ} (hKn : K ≤ n) :
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) ≤
      Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
  first
  | exact _root_.rpow_sum_Ico_lower_bound
  | exact _root_.rpow_sum_Ico_lower_bound (δ := δ) (hδ := hδ) (K := K) (n := n) (hKn := hKn)
  | solve | apply _root_.rpow_sum_Ico_lower_bound <;> assumption
  | solve | symm; apply _root_.rpow_sum_Ico_lower_bound <;> assumption

#print axioms recovered_4

lemma recovered_5
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (_hm : K ≤ m) :
    Finset.sum (Finset.Ico K (m + 1))
      (fun n ↦
        ((((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) * (a n) ^ 2)) ≤
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)) := by
  first
  | exact _root_.weighted_square_interval_lower_bound
  | exact _root_.weighted_square_interval_lower_bound (a := a) (δ := δ) (hδ := hδ) (K := K) (m := m) (_hm := _hm)
  | solve | apply _root_.weighted_square_interval_lower_bound <;> assumption
  | solve | symm; apply _root_.weighted_square_interval_lower_bound <;> assumption

#print axioms recovered_5

lemma recovered_6
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (hm : K ≤ m) :
    Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤
      (1 + δ) *
          (Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ))) +
        (K : ℝ) ^ (1 + δ) *
          Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) := by
  first
  | exact _root_.weighted_square_partial_sum_le_double_sum_add_correction
  | exact _root_.weighted_square_partial_sum_le_double_sum_add_correction (a := a) (δ := δ) (hδ := hδ) (K := K) (m := m) (hm := hm)
  | solve | apply _root_.weighted_square_partial_sum_le_double_sum_add_correction <;> assumption
  | solve | symm; apply _root_.weighted_square_partial_sum_le_double_sum_add_correction <;> assumption

#print axioms recovered_6

lemma recovered_7
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1))
        (fun k ↦ (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2)) ≤
        Finset.sum (Finset.Ico K (m + 1)) (fun k ↦ (k : ℝ) ^ (-(1 + δ))) := by
  first
  | exact _root_.double_sum_upper_bound_of_ennreal_tail_decay
  | exact _root_.double_sum_upper_bound_of_ennreal_tail_decay (a := a) (δ := δ) (hδ := hδ) (K := K) (hK := hK) (hTail := hTail)
  | solve | apply _root_.double_sum_upper_bound_of_ennreal_tail_decay <;> assumption
  | solve | symm; apply _root_.double_sum_upper_bound_of_ennreal_tail_decay <;> assumption

#print axioms recovered_7

lemma recovered_8
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∀ m ≥ K,
      (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (K : ℝ) ^ (-δ) := by
  first
  | exact _root_.square_tail_correction_bound_at_K
  | exact _root_.square_tail_correction_bound_at_K (a := a) (δ := δ) (hδ := hδ) (K := K) (hK := hK) (hTail := hTail)
  | solve | apply _root_.square_tail_correction_bound_at_K <;> assumption
  | solve | symm; apply _root_.square_tail_correction_bound_at_K <;> assumption

#print axioms recovered_8

lemma recovered_9
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    ∃ C : ℝ, ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤ C := by
  first
  | exact _root_.weighted_square_partial_sums_bounded_of_ennreal_tail_decay
  | exact _root_.weighted_square_partial_sums_bounded_of_ennreal_tail_decay (a := a) (δ := δ) (hδ := hδ) (K := K) (hK := hK) (hTail := hTail)
  | solve | apply _root_.weighted_square_partial_sums_bounded_of_ennreal_tail_decay <;> assumption
  | solve | symm; apply _root_.weighted_square_partial_sums_bounded_of_ennreal_tail_decay <;> assumption

#print axioms recovered_9

lemma recovered_10
    {a : ℕ → ℝ} {δ : ℝ} (m : ℕ) :
    Finset.sum (Finset.range m) (fun i ↦ |a (i + 1)|) ≤
      Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)) *
        Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))) := by
  first
  | exact _root_.shifted_finite_cauchy_schwarz_abs_bound
  | exact _root_.shifted_finite_cauchy_schwarz_abs_bound (a := a) (δ := δ) (m := m)
  | solve | apply _root_.shifted_finite_cauchy_schwarz_abs_bound <;> assumption
  | solve | symm; apply _root_.shifted_finite_cauchy_schwarz_abs_bound <;> assumption

#print axioms recovered_10

lemma recovered_11
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hWeighted : Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2)) :
    Summable (fun n ↦ |a n|) := by
  first
  | exact _root_.summable_abs_of_summable_weighted_sq
  | exact _root_.summable_abs_of_summable_weighted_sq (a := a) (δ := δ) (hδ := hδ) (hWeighted := hWeighted)
  | solve | apply _root_.summable_abs_of_summable_weighted_sq <;> assumption
  | solve | symm; apply _root_.summable_abs_of_summable_weighted_sq <;> assumption

#print axioms recovered_11

lemma recovered_12
    {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))) :
    Summable (fun n ↦ |a n|) := by
  first
  | exact _root_.summable_abs_of_eventually_sq_tail_decay
  | exact _root_.summable_abs_of_eventually_sq_tail_decay (a := a) (δ := δ) (hδ := hδ) (K := K) (hK := hK) (hTail := hTail)
  | solve | apply _root_.summable_abs_of_eventually_sq_tail_decay <;> assumption
  | solve | symm; apply _root_.summable_abs_of_eventually_sq_tail_decay <;> assumption

#print axioms recovered_12

theorem recovered_13
    {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite
      {k : ℕ |
        0 < k ∧
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
            ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)} := by
  first
  | exact _root_.tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs
  | exact _root_.tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs (a := a) (ha := ha) (ε := ε) (hε := hε)
  | solve | apply _root_.tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs <;> assumption
  | solve | symm; apply _root_.tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs <;> assumption

#print axioms recovered_13

theorem recovered_14
    {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in Filter.atTop,
      0 < k ∧
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
          ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) := by
  first
  | exact _root_.tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs
  | exact _root_.tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs (a := a) (ha := ha) (ε := ε) (hε := hε)
  | solve | apply _root_.tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs <;> assumption
  | solve | symm; apply _root_.tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs <;> assumption

#print axioms recovered_14



end Recovery_F_52b7fe09b132a75ce1792440
