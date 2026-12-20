/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import ReasLib.Analysis.Real.Sequence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sine of the reciprocal

`Real.sinInv` extends `x ↦ sin (1 / x)` by zero at the origin. It is odd,
bounded by one in absolute value, and continuous away from zero. It takes
both extreme values arbitrarily close to zero, so it fails to have a
punctured limit there while still satisfying the intermediate value property.
Multiplying by `x` gives a function with limit zero at the origin.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 3.1 and 3.3.
-/

@[expose] public section

open scoped Topology

namespace Real

/-- The sine of the reciprocal away from zero, extended by zero at zero. -/
noncomputable def sinInv (x : ℝ) : ℝ := if x = 0 then 0 else Real.sin (1 / x)

/-- At a nonzero argument, the extended sine of the reciprocal equals the sine of the reciprocal. -/
lemma sinInv_of_ne {x : ℝ} (hx : x ≠ 0) :
    sinInv x = Real.sin (1 / x) := by
  simp [sinInv, hx]

/-- The extended sine of the reciprocal is an odd function. -/
lemma sinInv_neg (x : ℝ) :
    sinInv (-x) = -sinInv x := by
  by_cases hx : x = 0
  · simp [sinInv, hx]
  · have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
    simp [sinInv, hx, hneg]

/-- The absolute value of the extended sine of the reciprocal is at most one. -/
lemma abs_sinInv_le_one (x : ℝ) :
    |sinInv x| ≤ 1 := by
  classical
  by_cases hx : x = 0
  · simp [sinInv, hx]
  · simpa [sinInv_of_ne hx] using Real.abs_sin_le_one (1 / x)

/-- The extended sine of the reciprocal is continuous on any set excluding zero. -/
lemma continuousOn_sinInv_of_zero_not_mem {s : Set ℝ} (hzero : 0 ∉ s) :
    ContinuousOn sinInv s := by
  have hx_ne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx hx0
    exact hzero (hx0 ▸ hx)
  have hsin : ContinuousOn (fun x : ℝ => Real.sin (1 / x)) s := by
    intro x hx
    have hcont :=
      Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ (hx_ne x hx))
    simpa [one_div] using! hcont.continuousWithinAt
  apply hsin.congr
  intro x hx
  exact sinInv_of_ne (hx_ne x hx)

/-- Arbitrarily close to zero there are ordered positive arguments where the extended sine of the reciprocal takes the values minus one and one. -/
lemma sinInv_hits_pm_one :
    ∀ ε > 0, ∃ t₁ t₂,
        0 < t₁ ∧ t₁ < t₂ ∧ t₂ < ε ∧
          sinInv t₁ = -1 ∧
            sinInv t₂ = 1 := by
  classical
  intro ε hε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htwopi_pos : 0 < 2 * Real.pi := by
    have : 0 < (2 : ℝ) := by norm_num
    exact mul_pos this hpi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * ε))
  have hn_pos : 0 < (n : ℝ) := by
    have : 0 < 1 / (2 * Real.pi * ε) := by
      have : 0 < 2 * Real.pi * ε := mul_pos htwopi_pos hε
      simpa [one_div] using inv_pos.mpr this
    exact lt_trans this hn
  set d₂ := Real.pi / 2 + 2 * Real.pi * (n : ℝ)
  set d₁ := 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ)
  have hd₁_eq : d₁ = d₂ + Real.pi := by
    have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    simp [d₁, d₂, this, add_comm, add_assoc]
  have htwo_pi_n_nonneg :
      0 ≤ 2 * Real.pi * (n : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hpi_pos))
      (by exact_mod_cast (Nat.zero_le n))
  have hd₂_pos : 0 < d₂ :=
    add_pos_of_pos_of_nonneg (half_pos hpi_pos) htwo_pi_n_nonneg
  have hthree_pi_pos : 0 < 3 * Real.pi / 2 := by
    have hnum : 0 < (3 : ℝ) * Real.pi := mul_pos (by norm_num : 0 < (3 : ℝ)) hpi_pos
    have hden : 0 < (2 : ℝ) := by norm_num
    simpa using div_pos hnum hden
  have hd₁_pos : 0 < d₁ :=
    add_pos_of_pos_of_nonneg hthree_pi_pos htwo_pi_n_nonneg
  set t₁ := 1 / d₁
  set t₂ := 1 / d₂
  have ht₁_pos : 0 < t₁ := by simpa [t₁] using inv_pos.mpr hd₁_pos
  have ht₂_pos : 0 < t₂ := by simpa [t₂] using inv_pos.mpr hd₂_pos
  have hd₂_lt_hd₁ : d₂ < d₁ := by
    have := add_lt_add_left hpi_pos d₂
    simpa [hd₁_eq] using this
  have ht₁_lt_ht₂ : t₁ < t₂ := by
    have := one_div_lt_one_div_of_lt hd₂_pos hd₂_lt_hd₁
    simpa [t₁, t₂] using this
  have htwopi_lt_d₂ : 2 * Real.pi * (n : ℝ) < d₂ := by
    have := add_lt_add_left (half_pos hpi_pos) (2 * Real.pi * (n : ℝ))
    simpa [d₂, add_comm, add_left_comm, add_assoc, two_mul] using this
  have ht₂_lt_inv :
      t₂ < 1 / (2 * Real.pi * (n : ℝ)) := by
    have := one_div_lt_one_div_of_lt (mul_pos htwopi_pos hn_pos) htwopi_lt_d₂
    simpa [t₂] using this
  have h_inv_lt :
      ε⁻¹ < 2 * Real.pi * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hn htwopi_pos
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using this
  have ht_inv_lt_eps :
      1 / (2 * Real.pi * (n : ℝ)) < ε := by
    have := one_div_lt_one_div_of_lt (inv_pos.mpr hε) h_inv_lt
    simpa [one_div] using this
  have ht₂_lt_eps : t₂ < ε := lt_trans ht₂_lt_inv ht_inv_lt_eps
  have htwo_pi_nat :
      2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    simp [mul_comm, mul_left_comm, Nat.cast_mul]
  have hsin_two_pi :
      Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    simpa [htwo_pi_nat] using Real.sin_nat_mul_pi (2 * n)
  have hcos_two_pi :
      Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
    simpa [htwo_pi_nat] using Real.cos_nat_mul_pi (2 * n)
  have hsin_d₂ :
      Real.sin d₂ = 1 := by
    have hcos :
        Real.sin d₂ = Real.cos (2 * Real.pi * (n : ℝ)) := by
      have := Real.sin_add (Real.pi / 2) (2 * Real.pi * (n : ℝ))
      have hsum :
          Real.pi / 2 + 2 * Real.pi * (n : ℝ) = d₂ := by
        simp [d₂]
      simpa [hsum, Real.sin_pi_div_two, Real.cos_pi_div_two, hsin_two_pi] using this
    simpa [hcos_two_pi] using hcos
  have hsin_d₁ :
      Real.sin d₁ = -1 := by
    have := Real.sin_add d₂ Real.pi
    simpa [hd₁_eq, Real.sin_pi, Real.cos_pi, hsin_d₂, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc]
    using this
  have ht₁_ne : t₁ ≠ 0 := ne_of_gt ht₁_pos
  have ht₂_ne : t₂ ≠ 0 := ne_of_gt ht₂_pos
  refine ⟨t₁, t₂, ht₁_pos, ht₁_lt_ht₂, ht₂_lt_eps, ?_, ?_⟩
  · have : Real.sin (1 / t₁) = -1 := by simpa [t₁, d₁] using hsin_d₁
    simpa [sinInv, ht₁_ne] using this
  · have : Real.sin (1 / t₂) = 1 := by simpa [t₂, d₂] using hsin_d₂
    simpa [sinInv, ht₂_ne] using this

private lemma sinInv_between_bounds {a b y : ℝ}
    (hy :
      (sinInv a < y ∧ y < sinInv b) ∨
        (sinInv a > y ∧ y > sinInv b)) :
    -1 < y ∧ y < 1 := by
  rcases hy with hy | hy
  · have hfa := abs_le.mp (abs_sinInv_le_one a)
    have hfb := abs_le.mp (abs_sinInv_le_one b)
    refine ⟨lt_of_le_of_lt hfa.1 hy.1, lt_of_lt_of_le hy.2 hfb.2⟩
  · have hfa := abs_le.mp (abs_sinInv_le_one a)
    have hfb := abs_le.mp (abs_sinInv_le_one b)
    refine ⟨lt_of_le_of_lt hfb.1 hy.2, lt_of_lt_of_le hy.1 hfa.2⟩

/-- The extended sine of the reciprocal is discontinuous at zero. -/
lemma not_continuousAt_sinInv_zero :
    ¬ ContinuousAt sinInv 0 := by
  classical
  intro hcont
  rcases (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt, ht₂_lt, _, hft₂⟩ :=
    sinInv_hits_pm_one δ hδ_pos
  have hf0 : sinInv 0 = 0 := by simp [sinInv]
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht₁_lt
  have hdist : dist t₂ 0 < δ := by
    have : |t₂| = t₂ := abs_of_pos ht₂_pos
    simpa [Real.dist_eq, this, sub_eq_add_neg] using ht₂_lt
  have hlt := hδ hdist
  have : dist (sinInv t₂) (sinInv 0) =
      (1 : ℝ) := by
    simp [hft₂, hf0]
  have : (1 : ℝ) < 1 / 2 := by simpa [this] using hlt
  norm_num at this

private lemma sinInv_intermediate_value_cross_zero {a b y : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hy :
      (sinInv a < y ∧ y < sinInv b) ∨
        (sinInv a > y ∧ y > sinInv b)) :
    ∃ c ∈ Set.Ioo a b, sinInv c = y := by
  classical
  have hεpos :
      0 < min (-a) b := lt_min (neg_pos.mpr ha) hb
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt, ht₂_lt, hft₁, hft₂⟩ :=
    sinInv_hits_pm_one (min (-a) b) hεpos
  have ht₂_lt_b : t₂ < b := lt_of_lt_of_le ht₂_lt (min_le_right (-a) b)
  have ha_lt_t₁ : a < t₁ := lt_trans ha ht₁_pos
  have hzero_not_mem : 0 ∉ Set.Icc t₁ t₂ := by
    intro h
    exact (not_lt_of_ge h.1) ht₁_pos
  have hcont :=
    continuousOn_sinInv_of_zero_not_mem (s := Set.Icc t₁ t₂) hzero_not_mem
  have hy_bounds := sinInv_between_bounds hy
  obtain ⟨c, hc, hfc⟩ :=
    intermediate_value_Ioo ht₁_lt.le hcont
      ⟨by simpa [hft₁] using hy_bounds.1,
        by simpa [hft₂] using hy_bounds.2⟩
  refine ⟨c, ?_, hfc⟩
  exact ⟨lt_trans ha_lt_t₁ hc.1, lt_trans hc.2 ht₂_lt_b⟩

/-- The extended sine of the reciprocal attains every value strictly between its endpoint values in the interior of the interval. -/
lemma sinInv_intermediate_value {a b y : ℝ} (hab : a < b)
    (hy : (sinInv a < y ∧ y < sinInv b) ∨
      (sinInv a > y ∧ y > sinInv b)) :
    ∃ c ∈ Set.Ioo a b, sinInv c = y := by
  classical
  by_cases hzero : 0 ∈ Set.Icc a b
  · have ha_le : a ≤ 0 := hzero.1
    have hb_ge : 0 ≤ b := hzero.2
    by_cases ha_lt : a < 0
    · by_cases hb_gt : 0 < b
      · exact sinInv_intermediate_value_cross_zero ha_lt hb_gt hy
      · have hb0 : b = 0 := le_antisymm (le_of_not_gt hb_gt) hb_ge
        have hεpos : 0 < min (-a) (1 : ℝ) :=
          lt_min (neg_pos.mpr ha_lt) (by norm_num)
        obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt, ht₂_lt, hft₁, hft₂⟩ :=
          sinInv_hits_pm_one (min (-a) 1) hεpos
        set u := -t₂
        set v := -t₁
        have huv : u < v := by simpa [u, v] using neg_lt_neg ht₁_lt
        have hau : a < u := by
          have : t₂ < -a := lt_of_lt_of_le ht₂_lt (min_le_left (-a) (1 : ℝ))
          simpa [u] using neg_lt_neg this
        have hvb : v < b := by simpa [v, hb0] using neg_lt_zero.mpr ht₁_pos
        have hzero' : 0 ∉ Set.Icc u v := by
          intro h
          have hv_nonneg : 0 ≤ v := h.2
          have hv_neg : v < 0 := by simpa [v, hb0] using neg_lt_zero.mpr ht₁_pos
          exact (lt_irrefl _ (lt_of_le_of_lt hv_nonneg hv_neg))
        have hcont :=
          continuousOn_sinInv_of_zero_not_mem (s := Set.Icc u v) hzero'
        have hy_bounds := sinInv_between_bounds hy
        obtain ⟨c, hc, hfc⟩ :=
          intermediate_value_Ioo huv.le hcont
            ⟨by simpa [sinInv_neg, u, hft₂] using hy_bounds.1,
              by simpa [sinInv_neg, v, hft₁] using hy_bounds.2⟩
        have hac : a < c := lt_trans hau hc.1
        have hcb : c < b := lt_trans hc.2 hvb
        exact ⟨c, ⟨hac, hcb⟩, hfc⟩
    · have ha0 : a = 0 := le_antisymm ha_le (le_of_not_gt ha_lt)
      have hb_gt : 0 < b := by simpa [ha0] using hab
      have hεpos : 0 < min b (1 : ℝ) := lt_min hb_gt (by norm_num)
      obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt, ht₂_lt, hft₁, hft₂⟩ :=
        sinInv_hits_pm_one (min b 1) hεpos
      have ht₂_lt_b : t₂ < b := lt_of_lt_of_le ht₂_lt (min_le_left b (1 : ℝ))
      have hzero' : 0 ∉ Set.Icc t₁ t₂ := by
        intro h
        exact (not_lt_of_ge h.1) ht₁_pos
      have hcont :=
        continuousOn_sinInv_of_zero_not_mem (s := Set.Icc t₁ t₂) hzero'
      have hy_bounds := sinInv_between_bounds hy
      obtain ⟨c, hc, hfc⟩ :=
        intermediate_value_Ioo ht₁_lt.le hcont
          ⟨by simpa [hft₁] using hy_bounds.1,
            by simpa [hft₂] using hy_bounds.2⟩
      have hac : a < c := by simpa [ha0] using lt_trans ht₁_pos hc.1
      have hcb : c < b := lt_trans hc.2 ht₂_lt_b
      exact ⟨c, ⟨hac, hcb⟩, hfc⟩
  · have hcont := continuousOn_sinInv_of_zero_not_mem (s := Set.Icc a b) hzero
    rcases hy with hy | hy
    · exact intermediate_value_Ioo hab.le hcont hy
    · exact intermediate_value_Ioo' hab.le hcont ⟨hy.2, hy.1⟩


open Filter

/-- The reciprocal sequence with denominator π n + π / 2. -/
noncomputable def sinInvSeq (n : ℕ) : ℝ :=
  1 / (Real.pi * (n : ℝ) + Real.pi / 2)

private lemma sinInvSeq_den_pos (n : ℕ) :
    0 < Real.pi * (n : ℝ) + Real.pi / 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_pos : 0 < Real.pi / 2 := by
    have : (0 : ℝ) < 2 := by norm_num
    exact div_pos hpi_pos this
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hmul_nonneg : 0 ≤ Real.pi * (n : ℝ) :=
    mul_nonneg hpi_pos.le hn_nonneg
  exact add_pos_of_nonneg_of_pos hmul_nonneg hpi2_pos

/-- Every term of the reciprocal sequence is positive. -/
lemma sinInvSeq_pos (n : ℕ) : 0 < sinInvSeq n :=
  one_div_pos.mpr (sinInvSeq_den_pos n)

/-- Every term of the reciprocal sequence is nonzero. -/
lemma sinInvSeq_ne_zero (n : ℕ) : sinInvSeq n ≠ 0 :=
  (ne_of_gt (sinInvSeq_pos n))

/-- The reciprocal sequence factors into 1 / π and the reciprocal of n + 1 / 2. -/
lemma sinInvSeq_eq (n : ℕ) :
    sinInvSeq n = (1 / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))) := by
  let s := (n : ℝ) + (1 / 2 : ℝ)
  have hden :
      Real.pi * (n : ℝ) + Real.pi / 2 =
        Real.pi * s := by
    ring
  have hrewrite :
      sinInvSeq n = 1 / (Real.pi * s) := by
    simp [sinInvSeq, hden, s]
  calc
    sinInvSeq n = 1 / (Real.pi * s) := hrewrite
    _ = 1 / (s * Real.pi) := by simp [s, mul_comm]
    _ = (1 / Real.pi) * (1 / s) :=
        (one_div_mul_one_div_rev Real.pi s).symm
    _ = (1 / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))) := by
        simp [s]

/-- The reciprocal sequence converges to zero. -/
lemma sin_inv_seq_tendsto :
    Tendsto sinInvSeq atTop (𝓝 (0 : ℝ)) := by
  have h_nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h_shift :
      Tendsto (fun n : ℕ => (n : ℝ) + (1 / 2 : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _ h_nat
  have h_inv :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + (1 / 2 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using! (tendsto_inv_atTop_zero.comp h_shift)
  have h_mul :
      Tendsto (fun n : ℕ =>
          ((1 : ℝ) / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))))
        atTop (𝓝 (0 : ℝ)) := by
    simpa using!
      (tendsto_const_nhds.mul h_inv :
        Tendsto
          (fun n : ℕ =>
            ((1 : ℝ) / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))))
          atTop (𝓝 (((1 : ℝ) / Real.pi) * 0)))
  have hfun :
      sinInvSeq =
        fun n : ℕ => (1 / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))) := by
    funext n; exact sinInvSeq_eq n
  simpa [hfun] using h_mul

/-- The sine of the reciprocal of the nth term is (-1) raised to n. -/
lemma sin_inv_seq_values (n : ℕ) :
    Real.sin (1 / sinInvSeq n) = (-1 : ℝ) ^ n := by
  have hsin :
      Real.sin (Real.pi * (n : ℝ) + Real.pi / 2)
          = Real.cos (Real.pi * (n : ℝ)) := by
    have := Real.sin_add (Real.pi * (n : ℝ)) (Real.pi / 2)
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc] using this
  have hcos :
      Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
    simpa [mul_comm] using Real.cos_nat_mul_pi n
  simp [sinInvSeq, hsin, hcos]

/-- Sine of the reciprocal has no real limit along the punctured neighborhood of zero. -/
lemma not_exists_tendsto_sin_inv_zero :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (1 / x)) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hseq : Tendsto sinInvSeq atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨sin_inv_seq_tendsto,
      Filter.Eventually.of_forall (fun n => sinInvSeq_ne_zero n)⟩
  have hpow : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 L) := by
    simpa only [Function.comp_def, sin_inv_seq_values] using hL.comp hseq
  exact not_exists_tendsto_neg_one_pow ⟨L, hpow⟩

/-- The product of x and the sine of its reciprocal tends to zero at zero. -/
lemma tendsto_mul_sin_inv_zero :
    Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds_nhds.mpr ?_
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hbound : |x * Real.sin (1 / x)| ≤ |x| := by
    calc
      |x * Real.sin (1 / x)| = |x| * |Real.sin (1 / x)| := abs_mul _ _
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |x| := mul_one _
  simpa only [Real.dist_eq, sub_zero] using
    lt_of_le_of_lt hbound (show |x| < ε by simpa only [Real.dist_eq, sub_zero] using hx)

end Real
