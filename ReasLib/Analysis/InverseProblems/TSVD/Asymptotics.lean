/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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
import Mathlib.Tactic.NormNum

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


/-- Once both TSVD index families eventually agree
with the same benchmark `optimalIndex b c p q σ`, their real-valued coercions
are asymptotically equivalent. -/
private lemma commonOptimalIndex_isEquivalent
    (b c p q σ : ℝ)
    (mV mE : ℕ → ℕ)
    (hV : mV =ᶠ[Filter.atTop] optimalIndex b c p q σ)
    (hE : mE =ᶠ[Filter.atTop] optimalIndex b c p q σ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (mV n : ℝ))
      (fun n ↦ (mE n : ℝ)) := by
  -- Eventual agreement with the same integer benchmark yields eventual equality
  -- after coercion to the real-valued parameter-choice interface.
  have hVEq :
      (fun n ↦ (mV n : ℝ)) =ᶠ[Filter.atTop] (fun n ↦ (mE n : ℝ)) := by
    filter_upwards [hV, hE] with n hnV hnE
    simp [hnV, hnE]
  exact hVEq.isEquivalent

/-- The floor-defined TSVD benchmark index tends to
`+∞` because it is asymptotically equivalent to the explicit benchmark
profile. -/
lemma optimalIndexCast_tendstoAtTop
    (b c p q σ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ) :
    Filter.Tendsto
      (fun n ↦ (optimalIndex b c p q σ n : ℝ))
      Filter.atTop
      Filter.atTop := by
  -- Transport `atTop` growth from the explicit profile to the floor-defined
  -- benchmark index through their asymptotic equivalence.
  exact
    (optimalIndexCast_isEquivalent_profile b c p q σ h_b h_c h_p h_q h_σ).tendsto_atTop_iff.2
      (optimalIndexProfile_tendstoAtTop b c p q σ h_b h_c h_p h_q h_σ)

/-- For positive scales and decay exponents greater than one, the real cast
of the benchmark cutoff is eventually positive. -/
lemma optimalIndexCast_eventually_pos
    (b c p q σ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ) :
    ∀ᶠ n in Filter.atTop, 0 < (optimalIndex b c p q σ n : ℝ) := by
  -- Growth to `+∞` eventually places the benchmark index beyond `0`.
  exact
    (optimalIndexCast_tendstoAtTop b c p q σ h_b h_c h_p h_q h_σ).eventually
      (Filter.Ioi_mem_atTop 0)

/-- The reciprocal benchmark scale tends to `0`
because `optimalIndex b c p q σ n → +∞`. -/
lemma optimalIndexInv_tendsto_zero
    (b c p q σ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ) :
    Filter.Tendsto
      (fun n ↦ ((optimalIndex b c p q σ n : ℝ))⁻¹)
      Filter.atTop
      (nhds 0) := by
  -- The reciprocal of an `atTop` real sequence vanishes.
  exact
    tendsto_inv_atTop_zero.comp
      (optimalIndexCast_tendstoAtTop b c p q σ h_b h_c h_p h_q h_σ)

/-- The explicit benchmark profile is sublinear
relative to the data size because its power exponent `1 / (p + q)` is strictly
below `1`. -/
lemma optimalIndexProfile_div_dataSize_tendsto_zero
    (b c p q σ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ) :
    Filter.Tendsto
      (fun n ↦ optimalIndexProfile b c p q σ n / (n : ℝ))
      Filter.atTop
      (nhds 0) := by
  let a : ℝ := 1 / (p + q)
  have hpq_gt_one : 1 < p + q := by
    linarith
  have ha_lt_one : a < 1 := by
    dsimp [a]
    have hpq_pos : 0 < p + q := by linarith
    have hlt : 1 / (p + q) < (1 : ℝ) := by
      exact
        (one_div_lt hpq_pos (by norm_num : (0 : ℝ) < 1)).2
          (by simpa using hpq_gt_one)
    simpa using hlt
  have h_decay_pos : 0 < 1 - a := by
    linarith
  have h_rewrite :
      (fun n ↦ optimalIndexProfile b c p q σ n / (n : ℝ)) =ᶠ[Filter.atTop]
        (fun n ↦
          ((b * c) ^ a) * (σ ^ 2) ^ (-a) * ((n : ℝ) ^ (a - 1))) := by
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast hn
    have hσsq_pos : 0 < σ ^ 2 := by positivity
    have h_ratio :
        ((σ ^ 2) / (n : ℝ)) ^ (-a) =
          (σ ^ 2) ^ (-a) * (n : ℝ) ^ a := by
      calc
        ((σ ^ 2) / (n : ℝ)) ^ (-a)
            = ((((σ ^ 2) / (n : ℝ))⁻¹) ^ a) := by
                rw [Real.rpow_neg_eq_inv_rpow]
        _ = (((n : ℝ) / (σ ^ 2)) ^ a) := by
              congr 2
              field_simp [hn_pos.ne', hσsq_pos.ne']
        _ = (n : ℝ) ^ a / (σ ^ 2) ^ a := by
              rw [Real.div_rpow hn_pos.le (show 0 ≤ σ ^ 2 by positivity)]
        _ = (σ ^ 2) ^ (-a) * (n : ℝ) ^ a := by
              rw [div_eq_mul_inv, Real.rpow_neg (show 0 ≤ σ ^ 2 by positivity), mul_comm]
    have hn_sub : (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a / (n : ℝ) := by
      rw [Real.rpow_sub hn_pos a 1, Real.rpow_one]
    calc
      optimalIndexProfile b c p q σ n / (n : ℝ)
          = ((b * c) ^ a) * (((σ ^ 2) / (n : ℝ)) ^ (-a)) / (n : ℝ) := by
              rw [optimalIndexProfile_def]
      _ = ((b * c) ^ a) * ((σ ^ 2) ^ (-a) * (n : ℝ) ^ a) / (n : ℝ) := by
            rw [h_ratio]
      _ = ((b * c) ^ a) * (σ ^ 2) ^ (-a) * ((n : ℝ) ^ a / (n : ℝ)) := by
            ring_nf
      _ = ((b * c) ^ a) * (σ ^ 2) ^ (-a) * ((n : ℝ) ^ (a - 1)) := by
            rw [hn_sub]
  refine Filter.Tendsto.congr' h_rewrite.symm ?_
  have h_power :
      Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) ^ (a - 1)))
        Filter.atTop
        (nhds 0) := by
    convert ((tendsto_rpow_neg_atTop h_decay_pos).comp tendsto_natCast_atTop_atTop) using 1
    ext n
    have hexp : a - 1 = -(1 - a) := by ring
    rw [hexp]
    simp
  have h_const :
      Filter.Tendsto
        (fun _ : ℕ ↦ ((b * c) ^ a) * (σ ^ 2) ^ (-a))
        Filter.atTop
        (nhds (((b * c) ^ a) * (σ ^ 2) ^ (-a))) :=
    tendsto_const_nhds
  simpa [mul_assoc] using h_const.mul h_power

/-- The floor-defined benchmark index eventually lies
strictly below half the data size, so the benchmark GCV denominator stays away
from `0`. -/
lemma eventually_two_mul_optimalIndex_lt
    (b c p q σ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ) :
    ∀ᶠ n in Filter.atTop, 2 * optimalIndex b c p q σ n < n := by
  have h_profile_small_dist :
      ∀ᶠ n in Filter.atTop,
        dist (optimalIndexProfile b c p q σ n / (n : ℝ)) 0 < (1 / 2 : ℝ) :=
    (Metric.tendsto_nhds.1
      (optimalIndexProfile_div_dataSize_tendsto_zero b c p q σ h_b h_c h_p h_q h_σ))
      (1 / 2) (by norm_num)
  filter_upwards [h_profile_small_dist, Filter.Ici_mem_atTop 1] with n hn_profile hn_pos
  have hn_real_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hprofile_nonneg : 0 ≤ optimalIndexProfile b c p q σ n := by
    rw [optimalIndexProfile_def]
    positivity
  have hratio_nonneg : 0 ≤ optimalIndexProfile b c p q σ n / (n : ℝ) := by
    positivity
  have h_profile_small :
      optimalIndexProfile b c p q σ n / (n : ℝ) < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, hprofile_nonneg, hn_real_pos.le, abs_of_nonneg, div_eq_mul_inv] using hn_profile
  have hprofile_lt_half :
      optimalIndexProfile b c p q σ n < (n : ℝ) / 2 := by
    have hmul := (div_lt_iff₀ hn_real_pos).mp h_profile_small
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hfloor_le :
      (optimalIndex b c p q σ n : ℝ) ≤ optimalIndexProfile b c p q σ n := by
    rw [optimalIndex_def]
    simpa only [optimalIndexProfile_def] using (Nat.floor_le hprofile_nonneg)
  have hcast :
      ((2 * optimalIndex b c p q σ n : ℕ) : ℝ) < (n : ℝ) := by
    have hbeta_half : (optimalIndex b c p q σ n : ℝ) < (n : ℝ) / 2 :=
      lt_of_le_of_lt hfloor_le hprofile_lt_half
    have htwice : 2 * (optimalIndex b c p q σ n : ℝ) < (n : ℝ) := by
      nlinarith
    simpa using htwice
  exact_mod_cast hcast

/-- A cutoff family eventually between the predecessor and the benchmark floor
is asymptotically equivalent to that floor after real coercion, provided the
floor is eventually positive and its reciprocal tends to zero. -/
lemma isEquivalent_optimalIndexCast_of_oneStep
    (b c p q σ : ℝ)
    (mV : ℕ → ℕ)
    (h_within :
      ∀ᶠ n in Filter.atTop,
        optimalIndex b c p q σ n - 1 ≤ mV n ∧ mV n ≤ optimalIndex b c p q σ n)
    (h_beta_pos :
      ∀ᶠ n in Filter.atTop, 0 < (optimalIndex b c p q σ n : ℝ))
    (h_beta_inv :
      Filter.Tendsto
        (fun n ↦ ((optimalIndex b c p q σ n : ℝ))⁻¹)
        Filter.atTop
        (nhds 0)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (mV n : ℝ))
      (fun n ↦ (optimalIndex b c p q σ n : ℝ)) := by
  have h_beta_ne :
      ∀ᶠ n in Filter.atTop, (optimalIndex b c p q σ n : ℝ) ≠ 0 :=
    h_beta_pos.mono fun _ hn ↦ ne_of_gt hn
  rw [Asymptotics.isEquivalent_iff_tendsto_one h_beta_ne]
  -- Control the normalized distance to `1` by the reciprocal benchmark error
  -- term coming from the one-step neighborhood.
  refine Metric.tendsto_nhds.2 ?_
  intro ε h_ε
  have h_inv_small :
      ∀ᶠ n in Filter.atTop,
        dist (((optimalIndex b c p q σ n : ℝ))⁻¹) 0 < ε :=
    Metric.tendsto_nhds.1 h_beta_inv ε h_ε
  filter_upwards [h_within, h_beta_pos, h_inv_small] with n hn_within hn_beta_pos hn_inv_small
  let β : ℝ := (optimalIndex b c p q σ n : ℝ)
  let α : ℝ := (mV n : ℝ)
  have hβ_nat_pos : 0 < optimalIndex b c p q σ n := Nat.cast_pos.mp hn_beta_pos
  have hβ_one_le : 1 ≤ optimalIndex b c p q σ n := Nat.succ_le_of_lt hβ_nat_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hn_beta_pos
  have hα_upper : α ≤ β := by
    dsimp [α, β]
    exact_mod_cast hn_within.2
  have hα_lower : β - 1 ≤ α := by
    have hcast : ((optimalIndex b c p q σ n - 1 : ℕ) : ℝ) ≤ α := by
      dsimp [α]
      exact_mod_cast hn_within.1
    simpa [α, β, Nat.cast_sub hβ_one_le] using hcast
  have hratio_le_one : α / β ≤ 1 := by
    have hdiv :
        α / β ≤ β / β :=
      div_le_div_of_nonneg_right hα_upper hn_beta_pos.le
    simpa [β, hn_beta_pos.ne'] using hdiv
  have hratio_ge : 1 - β⁻¹ ≤ α / β := by
    have hdiv :
        (β - 1) / β ≤ α / β :=
      div_le_div_of_nonneg_right hα_lower hn_beta_pos.le
    have hrewrite : (β - 1) / β = 1 - β⁻¹ := by
      calc
        (β - 1) / β = β / β - 1 / β := by ring
        _ = 1 - β⁻¹ := by simp [hβ_ne]
    simpa [hrewrite] using hdiv
  have hdist_nonneg : 0 ≤ 1 - α / β := by
    linarith
  have hdist_le : dist (α / β) 1 ≤ β⁻¹ := by
    have hmain : 1 - α / β ≤ β⁻¹ := by
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdist_nonneg]
    exact hmain
  have hβ_inv_lt : β⁻¹ < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (inv_nonneg.mpr hn_beta_pos.le), β] using hn_inv_small
  exact lt_of_le_of_lt hdist_le hβ_inv_lt

/-- A family trapped eventually between the benchmark
and every fixed sub-benchmark multiple is asymptotically equivalent to the
benchmark itself. -/
lemma isEquivalent_optimalIndexCast_of_scaledBounds
    (b c p q σ : ℝ)
    (mV : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_upper :
      ∀ᶠ n in Filter.atTop, (mV n : ℝ) ≤ (optimalIndex b c p q σ n : ℝ))
    (h_lower :
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ᶠ n in Filter.atTop,
          (1 - δ) * (optimalIndex b c p q σ n : ℝ) ≤ (mV n : ℝ)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (mV n : ℝ))
      (fun n ↦ (optimalIndex b c p q σ n : ℝ)) := by
  have h_beta_pos :
      ∀ᶠ n in Filter.atTop, 0 < (optimalIndex b c p q σ n : ℝ) :=
    optimalIndexCast_eventually_pos b c p q σ h_b h_c h_p h_q h_σ
  have h_beta_ne :
      ∀ᶠ n in Filter.atTop, (optimalIndex b c p q σ n : ℝ) ≠ 0 :=
    h_beta_pos.mono fun _ hn ↦ ne_of_gt hn
  rw [Asymptotics.isEquivalent_iff_tendsto_one h_beta_ne]
  -- Once the lower control is multiplicative, the final
  -- asymptotic-equivalence step is a direct ratio squeeze.
  refine Metric.tendsto_nhds.2 ?_
  intro ε h_ε
  let δ : ℝ := min (ε / 2) (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (half_pos h_ε) (by norm_num)
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hhalf_lt : ε / 2 < ε := by
      linarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
  have h_lowerδ :
      ∀ᶠ n in Filter.atTop,
        (1 - δ) * (optimalIndex b c p q σ n : ℝ) ≤ (mV n : ℝ) :=
    h_lower δ hδ_pos hδ_lt_one
  filter_upwards [h_upper, h_lowerδ, h_beta_pos] with n hn_upper hn_lower hn_beta_pos
  let β : ℝ := (optimalIndex b c p q σ n : ℝ)
  let α : ℝ := (mV n : ℝ)
  have hβ_ne : β ≠ 0 := ne_of_gt hn_beta_pos
  have hratio_le : α / β ≤ 1 := by
    have hdiv : α / β ≤ β / β :=
      div_le_div_of_nonneg_right hn_upper hn_beta_pos.le
    simpa [α, β, hβ_ne] using hdiv
  have hratio_ge : 1 - δ ≤ α / β := by
    have hdiv :
        ((1 - δ) * β) / β ≤ α / β :=
      div_le_div_of_nonneg_right hn_lower hn_beta_pos.le
    simpa [α, β, hβ_ne] using hdiv
  have hdist_nonneg : 0 ≤ 1 - α / β := by
    linarith
  have hdist_le : dist (α / β) 1 ≤ δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdist_nonneg]
    linarith
  exact lt_of_le_of_lt hdist_le hδ_lt_ε

end TsvdEstimation
