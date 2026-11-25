module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Asymptotics

public section

namespace TsvdEstimation

/-- The real-valued TSVD index profile tends to `+∞` as the sample size grows
when `b`, `c` and `σ` are positive and `p` and `q` are greater than one. -/
theorem optimalIndexProfile_tendstoAtTop
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    Filter.Tendsto (optimalIndexProfile b c p q σ) Filter.atTop Filter.atTop := by
  have hpq_pos : 0 < p + q :=
    add_pos (lt_trans zero_lt_one h_p) (lt_trans zero_lt_one h_q)
  have h_prefactor_pos : 0 < (b * c) ^ (1 / (p + q)) := by
    exact Real.rpow_pos_of_pos (mul_pos h_b h_c) _
  have h_ratio_tendsto_zero :
      Filter.Tendsto (fun n : ℕ ↦ (σ ^ 2) / (n : ℝ)) Filter.atTop (nhds 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (σ ^ 2)
  have h_ratio_eventually_pos :
      ∀ᶠ n : ℕ in Filter.atTop, (σ ^ 2) / (n : ℝ) ∈ Set.Ioi 0 := by
    refine (Filter.eventually_ge_atTop (1 : ℕ)).mono ?_
    intro n hn
    have hn_pos : 0 < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    exact div_pos (pow_pos h_σ 2) hn_pos
  have h_ratio_tendsto_nhdsGT_zero :
      Filter.Tendsto (fun n : ℕ ↦ (σ ^ 2) / (n : ℝ)) Filter.atTop
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨h_ratio_tendsto_zero, h_ratio_eventually_pos⟩
  have h_power_tendsto_atTop :
      Filter.Tendsto
        (fun n : ℕ ↦ ((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))
        Filter.atTop Filter.atTop := by
    have h_exponent_neg : -(1 / (p + q)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hpq_pos)
    exact (tendsto_rpow_neg_nhdsGT_zero h_exponent_neg).comp h_ratio_tendsto_nhdsGT_zero
  unfold optimalIndexProfile
  exact Filter.Tendsto.const_mul_atTop h_prefactor_pos h_power_tendsto_atTop

/-- The floor-defined optimal index is asymptotically equivalent to its
underlying real-valued profile as the sample size grows when `b`, `c` and `σ`
are positive and `p` and `q` are greater than one. -/
theorem optimalIndexCast_isEquivalent_profile
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (optimalIndex b c p q σ n : ℝ))
      (optimalIndexProfile b c p q σ) := by
  have h_floor :
      (fun n ↦ (optimalIndex b c p q σ n : ℝ)) =
        (fun x : ℝ ↦ (Nat.floor x : ℝ)) ∘ optimalIndexProfile b c p q σ := by
    funext n
    simp only [Function.comp_apply, optimalIndex_def, optimalIndexProfile_def]
  rw [h_floor]
  exact Asymptotics.isEquivalent_nat_floor.comp_tendsto
    (optimalIndexProfile_tendstoAtTop b c p q σ h_b h_c h_p h_q h_σ)

/-- For positive `b` and `c` and exponents `p, q > 1`, the explicit optimal-index
profile equals the discrepancy benchmark scaled by `(p + q - 1) ^ (1 / (p + q))`. -/
private theorem optimalIndexProfile_eq_scaled_discrepancyBenchmark
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) :
    optimalIndexProfile b c p q σ =
      fun n ↦
        ((p + q - 1) ^ (1 / (p + q))) *
          TsvdDiscrepancy.indexBenchmark b c p q σ n := by
  have hpq_sub_pos : 0 < p + q - 1 :=
    sub_pos.mpr (h_p.trans (lt_add_of_pos_right p (zero_lt_one.trans h_q)))
  have h_coeff :
      (p + q - 1) ^ (1 / (p + q)) * ((b * c) / (p + q - 1)) ^ (1 / (p + q)) =
        (b * c) ^ (1 / (p + q)) := by
    rw [← Real.mul_rpow hpq_sub_pos.le (div_nonneg (mul_pos h_b h_c).le hpq_sub_pos.le),
      ← mul_div_assoc, mul_div_cancel_left₀ _ hpq_sub_pos.ne']
  funext n
  simp only [optimalIndexProfile_def, TsvdDiscrepancy.indexBenchmark_def,
    TsvdDiscrepancy.indexConstant_def, ← mul_assoc, h_coeff]

/-- When `b`, `c` and `σ` are positive and `p, q > 1`, the estimation-error
minimizing TSVD truncation index is order-optimal relative to the
discrepancy-principle benchmark with factor `(p + q - 1) ^ (1 / (p + q))`. -/
theorem optimalIndex_isOrderOptimalWith_indexBenchmark
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ParameterChoice.IsOrderOptimalWith
      ((p + q - 1) ^ (1 / (p + q)))
      (fun n ↦ (optimalIndex b c p q σ n : ℝ))
      (TsvdDiscrepancy.indexBenchmark b c p q σ) := by
  have h_factor_pos : 0 < (p + q - 1) ^ (1 / (p + q)) := by
    exact Real.rpow_pos_of_pos
      (sub_pos.mpr (h_p.trans (lt_add_of_pos_right p (zero_lt_one.trans h_q)))) _
  refine (ParameterChoice.IsOrderOptimalWith_iff _ _ _).2 ?_
  refine ⟨h_factor_pos, ?_⟩
  have h_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (optimalIndex b c p q σ n : ℝ))
        (optimalIndexProfile b c p q σ) :=
    optimalIndexCast_isEquivalent_profile b c p q σ h_b h_c h_p h_q h_σ
  have h_scaled :
      optimalIndexProfile b c p q σ =ᶠ[Filter.atTop]
        (fun n ↦
          ((p + q - 1) ^ (1 / (p + q))) * TsvdDiscrepancy.indexBenchmark b c p q σ n) := by
    exact Filter.Eventually.of_forall
      (congrFun
        (optimalIndexProfile_eq_scaled_discrepancyBenchmark b c p q σ h_b h_c h_p h_q))
  exact h_profile.trans_eventuallyEq h_scaled

/-- When `b`, `c` and `σ` are positive and `p, q > 1`, the estimation-error
minimizing TSVD truncation index and the discrepancy-principle benchmark have
the same `Θ` rate as the sample size grows. -/
theorem optimalIndex_isTheta_indexBenchmark
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    (fun n ↦ (optimalIndex b c p q σ n : ℝ)) =Θ[Filter.atTop]
      TsvdDiscrepancy.indexBenchmark b c p q σ := by
  have h_order :
      ParameterChoice.IsOrderOptimalWith
        ((p + q - 1) ^ (1 / (p + q)))
        (fun n ↦ (optimalIndex b c p q σ n : ℝ))
        (TsvdDiscrepancy.indexBenchmark b c p q σ) :=
    optimalIndex_isOrderOptimalWith_indexBenchmark b c p q σ h_b h_c h_p h_q h_σ
  have h_scaled :
      (fun n ↦ (optimalIndex b c p q σ n : ℝ)) =Θ[Filter.atTop]
        (fun n ↦ ((p + q - 1) ^ (1 / (p + q))) * TsvdDiscrepancy.indexBenchmark b c p q σ n) :=
    (ParameterChoice.IsOrderOptimalWith.isEquivalent h_order).isTheta
  have h_const_ne := (ParameterChoice.IsOrderOptimalWith.pos h_order).ne'
  exact (Asymptotics.isTheta_const_mul_right h_const_ne).1 h_scaled

end TsvdEstimation
