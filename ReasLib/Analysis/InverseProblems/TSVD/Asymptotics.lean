module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

end TsvdEstimation
