/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of optimal TSVD parameters

For positive decay prefactors and noise level and exponents `p, q > 1`, the
real-valued optimal truncation profile tends to infinity. Taking its floor
preserves asymptotic equivalence. The integer index is asymptotically equivalent
to the discrepancy benchmark scaled by `(p + q - 1) ^ (1 / (p + q))`.

Applying the filter law `m ↦ c * m ^ (-p)` gives an optimal filter parameter
asymptotic to a positive constant times `(σ ^ 2 / n) ^ (p / (p + q))`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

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

section

open Filter Asymptotics
open scoped Topology

/-- If `b, c, σ` are positive and `p, q > 1`, any cutoff that eventually equals
the optimal TSVD index or its predecessor is asymptotically equivalent to the
real-valued optimal index profile. -/
theorem optimalIndexWindow_isEquivalent_profile {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {m : ℕ → ℕ} (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n) :
    IsEquivalent atTop (fun n ↦ (m n : ℝ)) (optimalIndexProfile b c p q σ) := by
  let M := optimalIndexProfile b c p q σ
  let β := optimalIndex b c p q σ
  have hMtop : Tendsto M atTop atTop := optimalIndexProfile_tendstoAtTop b c p q σ hb hc hp hq hσ
  have hMpos : ∀ᶠ n in atTop, 0 < M n := hMtop.eventually (eventually_gt_atTop 0)
  have hβratio : Tendsto (fun n ↦ (β n : ℝ) / M n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hMpos.mono fun n hn ↦ hn.ne')).1
      (optimalIndexCast_isEquivalent_profile b c p q σ hb hc hp hq hσ)
  have hInv : Tendsto (fun n ↦ 1 / M n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using! tendsto_inv_atTop_zero.comp hMtop
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun n ↦ (m n : ℝ) / M n) atTop (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ (β n : ℝ) / M n - 1 / M n)
    (h := fun n ↦ (β n : ℝ) / M n)
    (by simpa using hβratio.sub hInv) hβratio
  · filter_upwards [hwindow, hMpos] with n hn hMn
    have hbound : (β n : ℝ) - 1 ≤ (m n : ℝ) := by
      rcases hn with h | h
      · change m n = β n at h
        rw [h]
        linarith
      · have hcast : (m n : ℝ) + 1 = (β n : ℝ) := by exact_mod_cast h
        linarith
    simpa only [sub_div] using div_le_div_of_nonneg_right hbound hMn.le
  · filter_upwards [hwindow, hMpos] with n hn hMn
    have hbound : m n ≤ β n := by
      change m n = β n ∨ m n + 1 = β n at hn
      omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbound) hMn.le

end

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

/-- For positive `b`, `c` and `σ`, the TSVD index profile is pointwise nonnegative. -/
private theorem optimalIndexProfile_nonneg
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_σ : 0 < σ) :
    ∀ n, 0 ≤ optimalIndexProfile b c p q σ n := by
  -- Both factors in the explicit profile are nonnegative real powers of nonnegative bases.
  intro n
  change 0 ≤ ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))
  positivity

/-- For positive `b`, `c` and exponents `p, q > 1`, applying the filter law
`m ↦ c * m ^ (-p)` to the real TSVD index profile gives the benchmark at every sample size. -/
private theorem optimalFilterProfile_eq_parameterBenchmark
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (n : ℕ) :
    c * (optimalIndexProfile b c p q σ n ^ (-p)) =
      parameterBenchmark b c p q σ n := by
  have hpq_pos : 0 < p + q := by
    linarith
  have hpq_ne : p + q ≠ 0 := ne_of_gt hpq_pos
  have h_profile_base_nonneg : 0 ≤ ((b * c) ^ (1 / (p + q))) := by
    positivity
  have h_ratio_nonneg : 0 ≤ ((σ ^ 2) / (n : ℝ)) := by
    positivity
  have h_ratio_power_nonneg : 0 ≤ (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
    positivity
  have hb_nonneg : 0 ≤ b := le_of_lt h_b
  have hc_nonneg : 0 ≤ c := le_of_lt h_c
  -- Normalize the explicit profile to the benchmark constant and rate.
  rw [parameterBenchmark_def, parameterConstant_def, optimalIndexProfile]
  calc
    c * ((((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))) ^ (-p))
        =
          c *
            (((b * c) ^ (1 / (p + q))) ^ (-p) *
              (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) ^ (-p)) := by
          congr 1
          exact Real.mul_rpow h_profile_base_nonneg h_ratio_power_nonneg
    _ =
          c *
            ((b * c) ^ ((1 / (p + q)) * (-p)) *
              ((σ ^ 2) / (n : ℝ)) ^ ((-(1 / (p + q))) * (-p))) := by
          congr 1
          rw [← Real.rpow_mul (x := b * c) (by positivity) (1 / (p + q)) (-p)]
          rw [← Real.rpow_mul (x := (σ ^ 2) / (n : ℝ)) h_ratio_nonneg (-(1 / (p + q))) (-p)]
    _ =
          c *
            ((b * c) ^ (-(p / (p + q))) *
              ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
          congr 2
          · congr 1
            field_simp [hpq_ne]
          · congr 1
            field_simp [hpq_ne]
    _ =
          c *
            (b ^ (-(p / (p + q))) * c ^ (-(p / (p + q))) *
              ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
          rw [Real.mul_rpow hb_nonneg hc_nonneg]
    _ =
          (c * c ^ (-(p / (p + q))) * b ^ (-(p / (p + q)))) *
            ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)) := by
          ring
    _ =
          (c ^ (q / (p + q)) * b ^ (-(p / (p + q)))) *
            ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)) := by
          congr 1
          calc
            c * c ^ (-(p / (p + q))) * b ^ (-(p / (p + q)))
                = (c ^ (1 : ℝ) * c ^ (-(p / (p + q)))) * b ^ (-(p / (p + q))) := by
                    rw [Real.rpow_one]
            _ = c ^ ((1 : ℝ) + -(p / (p + q))) * b ^ (-(p / (p + q))) := by
                    rw [← Real.rpow_add h_c]
            _ = c ^ (q / (p + q)) * b ^ (-(p / (p + q))) := by
                    have hexp : (1 : ℝ) + -(p / (p + q)) = q / (p + q) := by
                      field_simp [hpq_ne]
                      ring_nf
                    rw [hexp]
    _ =
          ((c ^ q / b ^ p) ^ (1 / (p + q))) *
            ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)) := by
          congr 1
          calc
            c ^ (q / (p + q)) * b ^ (-(p / (p + q)))
                = c ^ (q * (1 / (p + q))) * b ^ (-(p / (p + q))) := by
                    congr 1
                    ring
            _ = (c ^ q) ^ (1 / (p + q)) * b ^ (-(p / (p + q))) := by
                    rw [← Real.rpow_mul hc_nonneg]
            _ = (c ^ q) ^ (1 / (p + q)) / (b ^ p) ^ (1 / (p + q)) := by
                    have hdiv :
                        (c ^ q) ^ (1 / (p + q)) / b ^ (p * (1 / (p + q))) =
                          (c ^ q) ^ (1 / (p + q)) * (b ^ (p * (1 / (p + q))))⁻¹ := by
                      rw [div_eq_mul_inv]
                    rw [← Real.rpow_mul hb_nonneg]
                    have hneg :
                        b ^ (-(p / (p + q))) = (b ^ (p * (1 / (p + q))))⁻¹ := by
                      rw [show p / (p + q) = p * (1 / (p + q)) by ring]
                      simpa using (Real.rpow_neg hb_nonneg (p * (1 / (p + q))))
                    rw [hneg]
                    exact hdiv.symm
            _ = (c ^ q / b ^ p) ^ (1 / (p + q)) := by
                    rw [← Real.div_rpow (by positivity) (by positivity)]

/-- The TSVD filter benchmark coefficient is positive for positive `b`, `c`
and exponents `p, q > 1`. -/
private theorem parameterConstant_pos
    (b c p q : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) :
    0 < parameterConstant b c p q := by
  -- Expand the constant and use positivity of the base of the real power.
  have hpq_pos : 0 < p + q := by
    linarith
  rw [parameterConstant_def]
  positivity

/-- For positive `b`, `c`, `σ` and exponents `p, q > 1`, the TSVD filter
parameter obtained by applying `m ↦ c * m ^ (-p)` to the floor-defined truncation
index is asymptotically optimal relative to the explicit power-law benchmark. -/
theorem optimalFilterParameter_isAsymptoticallyOptimal
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ParameterChoice.IsAsymptoticallyOptimal
      (optimalFilterParameter b c p q σ)
      (parameterBenchmark b c p q σ) := by
  have h_profile_nonneg :
      0 ≤ optimalIndexProfile b c p q σ := by
    exact optimalIndexProfile_nonneg b c p q σ h_b h_c h_σ
  have h_index_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (optimalIndex b c p q σ n : ℝ))
        (optimalIndexProfile b c p q σ) :=
    optimalIndexCast_isEquivalent_profile b c p q σ h_b h_c h_p h_q h_σ
  have h_power_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ ((optimalIndex b c p q σ n : ℝ) ^ (-p)))
        (fun n ↦ optimalIndexProfile b c p q σ n ^ (-p)) :=
    Asymptotics.IsEquivalent.rpow h_profile_nonneg h_index_profile
  have h_scaled_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (((fun _ : ℕ ↦ c) * fun n ↦ (optimalIndex b c p q σ n : ℝ) ^ (-p)))
        (((fun _ : ℕ ↦ c) * fun n ↦ optimalIndexProfile b c p q σ n ^ (-p))) := by
    -- Multiply the powered asymptotic by the prefactor `c` appearing in the TSVD filter law.
    have h_const :
        Asymptotics.IsEquivalent Filter.atTop (fun _ : ℕ ↦ c) (fun _ : ℕ ↦ c) :=
      Asymptotics.IsEquivalent.refl
    exact h_const.mul h_power_profile
  have h_core :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ c * ((optimalIndex b c p q σ n : ℝ) ^ (-p)))
        (parameterBenchmark b c p q σ) :=
    (h_scaled_profile.congr_left <|
      Filter.Eventually.of_forall fun n ↦ rfl).congr_right <|
        Filter.Eventually.of_forall
          (optimalFilterProfile_eq_parameterBenchmark b c p q σ h_b h_c h_p h_q)
  have h_def :
      optimalFilterParameter b c p q σ =ᶠ[Filter.atTop]
        (fun n ↦ c * ((optimalIndex b c p q σ n : ℝ) ^ (-p))) := by
    exact Filter.Eventually.of_forall (optimalFilterParameter_def b c p q σ)
  have h_result :
      Asymptotics.IsEquivalent Filter.atTop
        (optimalFilterParameter b c p q σ)
        (parameterBenchmark b c p q σ) := by
    -- Replace the left-hand side by the definition of the TSVD filter parameter.
    exact (h_core.symm.trans_eventuallyEq h_def.symm).symm
  exact ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent h_result

/-- For positive `b`, `c`, `σ` and exponents `p, q > 1`, the TSVD optimal
filter parameter and its power-law benchmark are asymptotically equivalent as
the sample size tends to infinity. -/
theorem optimalFilterParameter_isEquivalent_benchmark
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    Asymptotics.IsEquivalent Filter.atTop
      (optimalFilterParameter b c p q σ)
      (parameterBenchmark b c p q σ) := by
  exact ParameterChoice.IsAsymptoticallyOptimal.isEquivalent
    (optimalFilterParameter_isAsymptoticallyOptimal b c p q σ h_b h_c h_p h_q h_σ)

/-- For positive `b`, `c`, `σ` and exponents `p, q > 1`, the TSVD optimal
filter parameter is order-optimal with constant
`parameterConstant b c p q` relative to the power-law rate
`fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))`. -/
theorem optimalFilterParameter_isOrderOptimalWith
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ParameterChoice.IsOrderOptimalWith
      (parameterConstant b c p q)
      (optimalFilterParameter b c p q σ)
      (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
  have hOrder :
      0 < parameterConstant b c p q ∧
        Asymptotics.IsEquivalent Filter.atTop
          (optimalFilterParameter b c p q σ)
          (fun n ↦ parameterConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))) := by
    -- Pair the positive TSVD constant with the already-established benchmark equivalence.
    refine ⟨parameterConstant_pos b c p q h_b h_c h_p h_q, ?_⟩
    have h_benchmark :
        Asymptotics.IsEquivalent Filter.atTop
          (optimalFilterParameter b c p q σ)
          (parameterBenchmark b c p q σ) :=
      optimalFilterParameter_isEquivalent_benchmark b c p q σ h_b h_c h_p h_q h_σ
    have h_benchmark_def :
        parameterBenchmark b c p q σ =ᶠ[Filter.atTop]
          (fun n ↦ parameterConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))) := by
      exact Filter.Eventually.of_forall (parameterBenchmark_def b c p q σ)
    exact h_benchmark.trans_eventuallyEq h_benchmark_def
  exact (ParameterChoice.IsOrderOptimalWith_iff _ _ _).2 hOrder

end TsvdEstimation
