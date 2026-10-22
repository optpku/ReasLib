import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence
import ReasLib.Analysis.SpecialFunctions.Pow
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_260a837fc1b54b02d744b18a




                                                                               

noncomputable section

section

                                                                                             
                                                                                          
                                                                                         
                                                                
                                                                        
                                                                                                
                                                                                               
                                                      
                                                                                            
                 

variable {a : ℕ → ℝ} {γ : PosReal}

variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)

                                                                                          

abbrev recovered_0 (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a (k + 1) ≤ a k / 2).card

                                                                                    
               

example : @recovered_0 = (by first | exact @_root_.QuadraticStepRecurrence.halvingCount | (apply _root_.QuadraticStepRecurrence.halvingCount <;> assumption) | (intros; apply _root_.QuadraticStepRecurrence.halvingCount <;> assumption)) := rfl
#print axioms recovered_0
abbrev halvingCount (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a (k + 1) ≤ a k / 2).card

                                                                                    
               

abbrev recovered_1 (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a k / 2 < a (k + 1)).card

                                                                                   

example : @recovered_1 = (by first | exact @_root_.QuadraticStepRecurrence.strictHalfRatioCount | (apply _root_.QuadraticStepRecurrence.strictHalfRatioCount <;> assumption) | (intros; apply _root_.QuadraticStepRecurrence.strictHalfRatioCount <;> assumption)) := rfl
#print axioms recovered_1
abbrev strictHalfRatioCount (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a k / 2 < a (k + 1)).card

                                                                                   

lemma recovered_2
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2) :
    Antitone a := by
  exact _root_.QuadraticStepRecurrence.quadratic_step_recurrence_antitone (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep

#print axioms recovered_2
alias «quadratic_step_recurrence_antitone» := recovered_2

private lemma recovered_3 (m : ℕ) :
    halvingCount a (m + 1) =
      halvingCount a m + if a (m + 1) ≤ a m / 2 then 1 else 0 := by
  classical
  by_cases hm : a (m + 1) ≤ a m / 2
  · rw [halvingCount, halvingCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]
  · rw [halvingCount, halvingCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]

#print axioms recovered_3
alias «halvingCount_succ» := recovered_3

private lemma recovered_4 (m : ℕ) :
    strictHalfRatioCount a (m + 1) =
      strictHalfRatioCount a m + if a m / 2 < a (m + 1) then 1 else 0 := by
  classical
  by_cases hm : a m / 2 < a (m + 1)
  · rw [strictHalfRatioCount, strictHalfRatioCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]
  · rw [strictHalfRatioCount, strictHalfRatioCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]

#print axioms recovered_4
alias «strictHalfRatioCount_succ» := recovered_4

private lemma recovered_5 (m : ℕ) :
    halvingCount a m + strictHalfRatioCount a m = m := by
  classical
                                                     
  simpa [halvingCount, strictHalfRatioCount, not_le] using
    ((Finset.range m).card_filter_add_card_filter_not fun k ↦ a (k + 1) ≤ a k / 2)

#print axioms recovered_5
alias «halvingCount_add_strictHalfRatioCount_eq» := recovered_5

lemma recovered_6
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (k : ℕ)
    (hak : 0 < a k)
    (hak_succ : 0 < a (k + 1))
    (hhalf : a k / 2 < a (k + 1)) :
    1 / (2 * (γ : ℝ)) ≤ 1 / a (k + 1) - 1 / a k := by
  exact _root_.QuadraticStepRecurrence.reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep k hak hak_succ hhalf

#print axioms recovered_6
alias «reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio» := recovered_6

lemma recovered_7
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (m : ℕ) :
    a m ≤ ((1 / 2 : ℝ) ^ halvingCount a m) * a 0 := by
  exact _root_.QuadraticStepRecurrence.geometric_prefix_bound_of_halving_count (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep m

#print axioms recovered_7
alias «geometric_prefix_bound_of_halving_count» := recovered_7

lemma recovered_8
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (m : ℕ) (hm_pos : 0 < a m) :
    (strictHalfRatioCount a m : ℝ) / (2 * (γ : ℝ)) ≤ 1 / a m - 1 / a 0 := by
  exact _root_.QuadraticStepRecurrence.reciprocal_prefix_bound_of_strict_half_ratio_count (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep m hm_pos

#print axioms recovered_8
alias «reciprocal_prefix_bound_of_strict_half_ratio_count» := recovered_8

private lemma recovered_9 {h r m : ℕ} (hsum : h + r = m) :
    ((m : ℝ) / 2 ≤ h) ∨ ((m : ℝ) / 2 ≤ r) := by
                                                                                          
                                       
  have hsum_real : (h : ℝ) + r = m := by
    exact_mod_cast hsum
  by_cases hh : ((m : ℝ) / 2 ≤ h)
  · exact Or.inl hh
  · right
    linarith

#print axioms recovered_9
alias «half_count_dichotomy_of_partition» := recovered_9

private lemma recovered_10
    {a0 : ℝ} (ha0 : 0 ≤ a0) {h m : ℕ}
    (hhalf : ((m : ℝ) / 2 ≤ h)) :
    ((1 / 2 : ℝ) ^ h) * a0 ≤ ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 := by
                                                                                  
  have hpow :
      ((1 / 2 : ℝ) ^ h) ≤ (1 / 2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) h]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhalf
  exact mul_le_mul_of_nonneg_right hpow ha0

#print axioms recovered_10
alias «geometric_branch_le_target_of_halving_count» := recovered_10

private lemma recovered_11
    {x : ℝ} (hx : 0 < x) {r m : ℕ} (hm : 1 ≤ m)
    (hhalf : ((m : ℝ) / 2 ≤ r))
    (hrecip : (r : ℝ) / (2 * (γ : ℝ)) ≤ 1 / x) :
    x ≤ 4 * (γ : ℝ) / (m : ℝ) := by
                                                                           
  have hm_real_pos : 0 < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 0) hm)
  have hx_nonneg : 0 ≤ x := le_of_lt hx
  have hγ_pos : 0 < (γ : ℝ) := PosReal.coe_pos γ
  have htwoγ_pos : 0 < 2 * (γ : ℝ) := by positivity
  have hm_le_two_r : (m : ℝ) ≤ 2 * (r : ℝ) := by
    linarith
                                                                              
  have hr_le_div : (r : ℝ) ≤ (2 * (γ : ℝ)) / x := by
    have hdiv := (div_le_iff₀ htwoγ_pos).mp hrecip
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hrx_le : (r : ℝ) * x ≤ 2 * (γ : ℝ) := by
    calc
      (r : ℝ) * x ≤ ((2 * (γ : ℝ)) / x) * x := by
        exact mul_le_mul_of_nonneg_right hr_le_div hx_nonneg
      _ = 2 * (γ : ℝ) := by
        field_simp [hx.ne']
                                                                                          
  have hmx_le : (m : ℝ) * x ≤ 4 * (γ : ℝ) := by
    calc
      (m : ℝ) * x ≤ (2 * (r : ℝ)) * x := by
        exact mul_le_mul_of_nonneg_right hm_le_two_r hx_nonneg
      _ = 2 * ((r : ℝ) * x) := by ring
      _ ≤ 2 * (2 * (γ : ℝ)) := by gcongr
      _ = 4 * (γ : ℝ) := by ring
  exact (le_div_iff₀ hm_real_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmx_le)

#print axioms recovered_11
alias «sublinear_branch_le_target_of_strict_half_ratio_count» := recovered_11

lemma recovered_12
    {a0 : ℝ} (ha0 : 0 < a0) (ε : PosReal) {m : ℕ}
    (hlog :
      (2 / Real.log 2) * (Real.log a0 + Real.log (1 / (ε : ℝ))) ≤ (m : ℝ)) :
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε := by
                                                                           
  have hε_pos : 0 < (ε : ℝ) := PosReal.coe_pos ε
  have hlog2_pos : 0 < Real.log 2 := by
    exact Real.log_pos (by norm_num)
  have hscaled :
      Real.log a0 + Real.log (1 / (ε : ℝ)) ≤ ((m : ℝ) / 2) * Real.log 2 := by
    have hquot :
        (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / Real.log 2 ≤ (m : ℝ) := by
      have hrewrite :
          (2 / Real.log 2) * (Real.log a0 + Real.log (1 / (ε : ℝ))) =
            (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / Real.log 2 := by
        ring
      rw [hrewrite] at hlog
      exact hlog
    have hmul :
        2 * (Real.log a0 + Real.log (1 / (ε : ℝ))) ≤ (m : ℝ) * Real.log 2 := by
      exact (div_le_iff₀ hlog2_pos).mp hquot
    calc
      Real.log a0 + Real.log (1 / (ε : ℝ)) =
          (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / 2 := by
        ring
      _ ≤ ((m : ℝ) * Real.log 2) / 2 := by
        exact div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((m : ℝ) / 2) * Real.log 2 := by
        ring
                                                                                          
  have hlog_compare :
      Real.log (a0 * (1 / (ε : ℝ))) ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
    rw [show Real.log (a0 * (1 / (ε : ℝ))) = Real.log (a0 * ((ε : ℝ)⁻¹)) by simp [one_div]]
    rw [Real.log_mul ha0.ne' (inv_ne_zero ε.2.ne')]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    simpa [one_div] using hscaled
  have hmul_le :
      a0 * (1 / (ε : ℝ)) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    exact (Real.log_le_log_iff (mul_pos ha0 (one_div_pos.mpr hε_pos))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp hlog_compare
                                                                                          
  have hpow_pos : 0 < (2 : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbound :
      a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) ≤ ε := by
    have hmul_eps : a0 ≤ ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      calc
        a0 = (a0 * (1 / (ε : ℝ))) * ε := by
          field_simp [hε_pos.ne']
        _ ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) * ε := by
          gcongr
        _ = ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
          ring
    exact (div_le_iff₀ hpow_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_eps)
  have hhalf :
      (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
    rw [show (1 / 2 : ℝ) = ((2 : ℝ)⁻¹) by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 = a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      rw [hhalf]
      ring
    _ ≤ ε := hbound
#print axioms recovered_12
alias «geometric_term_le_epsilon_of_log_bound» := recovered_12
include ha_nonneg hstep

                                                              
                                                                                             
               
                                                             

lemma recovered_13
    {n : ℕ} (hn : 2 ≤ n) :
    a n ≤
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * (γ : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  exact _root_.QuadraticStepRecurrence.le_max_geometric_or_sublinear (γ := (γ : ℝ)) (PosReal.coe_pos γ) ha_nonneg hstep hn

#print axioms recovered_13
alias «nonnegative_sequence_le_max_geometric_or_sublinear_of_quadratic_step_recurrence» := recovered_13

lemma recovered_14
    (ε : PosReal)
    {n : ℕ}
    (hn :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) +
        1 ≤
        (n : ℝ)) :
    a n ≤ ε := by
                                                                      
  have hthreshold_pos : 0 < 4 * (γ : ℝ) / (ε : ℝ) := by
    exact div_pos (mul_pos (by norm_num) (PosReal.coe_pos γ)) (PosReal.coe_pos ε)
  have hone_lt_n : (1 : ℝ) < n := by
    have hmax_pos :
        0 < max
            ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
            (4 * (γ : ℝ) / (ε : ℝ)) := by
      exact lt_of_lt_of_le hthreshold_pos (le_max_right _ _)
    linarith
  have hn_nat_lt : (1 : ℕ) < n := by
    exact_mod_cast hone_lt_n
  have hn_nat : 2 ≤ n := Nat.succ_le_of_lt hn_nat_lt
                                                                     
  have hmain :=
    nonnegative_sequence_le_max_geometric_or_sublinear_of_quadratic_step_recurrence
      (a := a) (γ := γ) ha_nonneg hstep hn_nat
  have hmax_le :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) ≤
        (n : ℝ) - 1 := by
    linarith
  have hgeom_threshold :
      (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))) ≤
        (((n - 1 : ℕ) : ℝ)) := by
    have hgeom_to_sub : (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))) ≤
        (n : ℝ) - 1 := by
      exact le_trans (le_max_left _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hgeom_to_sub
    exact hgeom_to_sub
  have hsub_threshold :
      4 * (γ : ℝ) / (ε : ℝ) ≤ (((n - 1 : ℕ) : ℝ)) := by
    have hsub_to_sub : 4 * (γ : ℝ) / (ε : ℝ) ≤ (n : ℝ) - 1 := by
      exact le_trans (le_max_right _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hsub_to_sub
    exact hsub_to_sub
  have hgeom_le_eps :
      ((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0 ≤ ε := by
    by_cases ha0_zero : a 0 = 0
    · simpa [ha0_zero] using (show (0 : ℝ) ≤ ε by exact (PosReal.coe_pos ε).le)
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nonneg 0) (Ne.symm ha0_zero)
      exact geometric_term_le_epsilon_of_log_bound ha0_pos ε hgeom_threshold
  have hsub_le_eps :
      4 * (γ : ℝ) / (((n - 1 : ℕ) : ℝ)) ≤ ε := by
    have hm_pos : 0 < (((n - 1 : ℕ) : ℝ)) := by
      have hm_nat : 1 ≤ n - 1 := by
        omega
      exact_mod_cast hm_nat
    have hmul :
        4 * (γ : ℝ) ≤ ε * (((n - 1 : ℕ) : ℝ)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (div_le_iff₀ (PosReal.coe_pos ε)).mp hsub_threshold
    exact (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hmax_target :
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * (γ : ℝ) / (((n - 1 : ℕ) : ℝ))) ≤ ε := by
    exact max_le hgeom_le_eps hsub_le_eps
  exact le_trans hmain hmax_target
#print axioms recovered_14
alias «nonnegative_sequence_le_epsilon_of_quadratic_step_recurrence» := recovered_14
end


end


end Recovery_F_260a837fc1b54b02d744b18a
