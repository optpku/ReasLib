/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.SpecialFunctions.BetaMoments
public import ReasLib.Analysis.SpecialFunctions.QuadraticPowers
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted integrals of normalized quadratics

Splitting at the vertex bounds each weighted moment by a chord integral and an endpoint term.
The linear and cubic bounds evaluate the chord integral, and a separate comparison shows
antitonicity in the linear coefficient parameter. The completed-square bound instead
controls the linear moment by a Beta integral and a cubic-weighted remainder.
-/

public section

namespace Real

open MeasureTheory

/-- For `c² ≤ A`, `0 < c ≤ 1`, and `r > 0`, the moment of
`(normalizedQuadratic c A t)^r` with natural weight `t^k` on `[0, 1]` is bounded
by the moment of its chord power on `[0, 1/c]` plus its endpoint power divided by `k + 1`.

The quadratic lies under `1 - c * t` to the left of its vertex `c/A`. Feasibility
gives `c/A ≤ 1/c`, so this chord is nonnegative up to the split and the first integral
can be extended to `1/c`. The split is at `min (c/A) 1`; to its right the quadratic
is bounded by its value at one, and this second interval is empty if the vertex is beyond one. -/
theorem integral_normalizedQuadratic_le_chord_add_tail {c A : ℝ}
    (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * normalizedQuadratic c A t ^ r)
      ≤ (∫ t in (0 : ℝ)..1 / c, t ^ k * (1 - c * t) ^ r) + normalizedQuadratic c A 1 ^ r / (k + 1) := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hfeas
  set t₀ : ℝ := c / A with ht₀def
  have ht₀pos : 0 < t₀ := by positivity
  set s : ℝ := min t₀ 1 with hsdef
  have hs0 : 0 < s := lt_min ht₀pos one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hcont : Continuous fun u : ℝ => u ^ k * normalizedQuadratic c A u ^ r :=
    continuous_pow_mul_normalizedQuadratic_rpow c A k hr.le
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u ^ k * normalizedQuadratic c A u ^ r) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hchordcont : Continuous fun u : ℝ => u ^ k * (1 - c * u) ^ r :=
    (by fun_prop : Continuous fun u : ℝ => u ^ k).mul
      ((continuous_rpow_const hr.le).comp (by fun_prop))
  have hsc : s ≤ 1 / c := by
    rcases min_cases t₀ 1 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hsdef, h, ht₀def, le_div_iff₀ hc, div_mul_eq_mul_div, div_le_one hA]
      nlinarith [hfeas]
    · rw [hsdef, h, le_div_iff₀ hc]
      linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
  have hfirst : (∫ u in (0 : ℝ)..s, u ^ k * normalizedQuadratic c A u ^ r)
      ≤ ∫ u in (0 : ℝ)..1 / c, u ^ k * (1 - c * u) ^ r := by
    have hle : (∫ u in (0 : ℝ)..s, u ^ k * normalizedQuadratic c A u ^ r)
        ≤ ∫ u in (0 : ℝ)..s, u ^ k * (1 - c * u) ^ r := by
      refine intervalIntegral.integral_mono_on hs0.le (hint 0 s)
        (hchordcont.intervalIntegrable _ _) ?_
      intro u hu
      obtain ⟨hu0, hus⟩ := hu
      have huv : A * u ≤ c := by
        have hut : u ≤ t₀ := le_trans hus (min_le_left _ _)
        rw [ht₀def, le_div_iff₀ hA] at hut
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (normalizedQuadratic_nonneg hfeas u)
          (normalizedQuadratic_le_chord hu0 huv) hr.le) (pow_nonneg hu0 k)
    refine hle.trans ?_
    have hrest : 0 ≤ ∫ u in s..1 / c, u ^ k * (1 - c * u) ^ r := by
      refine intervalIntegral.integral_nonneg hsc ?_
      intro u hu
      have : 0 ≤ 1 - c * u := by
        have := hu.2
        rw [le_div_iff₀ hc] at this
        linarith
      exact mul_nonneg (pow_nonneg (le_trans hs0.le hu.1) k) (Real.rpow_nonneg this _)
    have hadd : (∫ u in (0 : ℝ)..s, u ^ k * (1 - c * u) ^ r)
        + (∫ u in s..1 / c, u ^ k * (1 - c * u) ^ r)
        = ∫ u in (0 : ℝ)..1 / c, u ^ k * (1 - c * u) ^ r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hchordcont.intervalIntegrable 0 s) (hchordcont.intervalIntegrable s (1 / c))
    linarith
  have hsecond : (∫ u in s..1, u ^ k * normalizedQuadratic c A u ^ r) ≤ normalizedQuadratic c A 1 ^ r / (k + 1) := by
    have hBnn : (0 : ℝ) ≤ normalizedQuadratic c A 1 ^ r := Real.rpow_nonneg (normalizedQuadratic_nonneg hfeas 1) _
    have hQB : ∀ u ∈ Set.Icc s 1, normalizedQuadratic c A u ≤ normalizedQuadratic c A 1 := by
      intro u hu
      rcases le_or_gt t₀ u with h | h
      · rw [ht₀def, div_le_iff₀ hA] at h
        exact normalizedQuadratic_le_at_one hA.le (by linarith) hu.2
      · have hu1 : u = 1 := by
          rcases min_cases t₀ 1 with ⟨he, _⟩ | ⟨he, _⟩
          · rw [hsdef, he] at hu; linarith [hu.1]
          · rw [hsdef, he] at hu; linarith [hu.1, hu.2]
        rw [hu1]
    have hle : (∫ u in s..1, u ^ k * normalizedQuadratic c A u ^ r)
        ≤ ∫ u in s..1, normalizedQuadratic c A 1 ^ r * u ^ k := by
      refine intervalIntegral.integral_mono_on hs1 (hint s 1)
        ((by fun_prop : Continuous fun u : ℝ => normalizedQuadratic c A 1 ^ r * u ^ k).intervalIntegrable _ _) ?_
      intro u hu
      have := Real.rpow_le_rpow (normalizedQuadratic_nonneg hfeas u) (hQB u hu) hr.le
      nlinarith [pow_nonneg (le_trans hs0.le hu.1) k, this, hBnn]
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hsk : (0 : ℝ) ≤ s ^ (k + 1) := pow_nonneg hs0.le _
    rw [one_pow, ← mul_div_assoc]
    gcongr
    nlinarith [mul_nonneg hBnn hsk]
  linarith

/-- At fixed `A`, increasing the coefficient from `c₁` to `c₂` decreases the
integral on `[0, 1]` of the normalized quadratic to a nonnegative real power `r`
with natural weight `t^k`. Feasibility `c₂² ≤ A` makes the smaller quadratic
nonnegative, and pointwise comparison gives nonnegativity for the other quadratic. -/
lemma integral_normalizedQuadratic_le_of_le_coeff {c₁ c₂ A : ℝ}
    (hle : c₁ ≤ c₂) (hfeas : c₂ ^ 2 ≤ A) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * normalizedQuadratic c₂ A t ^ r)
      ≤ ∫ t in (0 : ℝ)..1, t ^ k * normalizedQuadratic c₁ A t ^ r := by
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_pow_mul_normalizedQuadratic_rpow c₂ A k hr).intervalIntegrable _ _)
    ((continuous_pow_mul_normalizedQuadratic_rpow c₁ A k hr).intervalIntegrable _ _) ?_
  intro u hu
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.1 k)
  refine Real.rpow_le_rpow (normalizedQuadratic_nonneg hfeas u) ?_ hr
  simp only [normalizedQuadratic]
  nlinarith [hu.1, hle]

/-- For `c² ≤ A`, `0 < c ≤ 1`, and `r > 0`, the linear moment of the normalized
quadratic to the power `r` on `[0, 1]` is bounded by the scaled linear Beta value
plus half the endpoint power. -/
theorem integral_mul_normalizedQuadratic_le_tail {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..1, t * normalizedQuadratic c A t ^ r)
      ≤ 1 / (c ^ 2 * ((r + 1) * (r + 2))) + normalizedQuadratic c A 1 ^ r / 2 := by
  have h := integral_normalizedQuadratic_le_chord_add_tail hfeas hc hc1 hr 1
  simp only [pow_one] at h
  rw [intervalIntegral.integral_mul_rpow_one_sub_mul hr hc,
    show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
  exact h

/-- For `c² ≤ A`, `0 < c ≤ 1`, and `r > 0`, the cubic moment of the normalized
quadratic to the power `r` on `[0, 1]` is bounded by the scaled cubic Beta value
plus one quarter of the endpoint power. -/
theorem integral_cube_mul_normalizedQuadratic_le_tail {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * normalizedQuadratic c A t ^ r)
      ≤ 6 / (c ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4))) + normalizedQuadratic c A 1 ^ r / 4 := by
  have h := integral_normalizedQuadratic_le_chord_add_tail hfeas hc hc1 hr 3
  rw [intervalIntegral.integral_cube_mul_rpow_one_sub_mul hr hc,
    show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at h
  exact h

/-- For `c² ≤ A`, `0 < c ≤ 1`, and `1 ≤ r`, the linear moment of the normalized
quadratic to the power `r` on `[0, 1]` is bounded by the chord Beta integral
with exponent `2 * r` on `[0, 1/c]` plus `r * (A - c²)` times the cubic
moment with exponent `r - 1` on `[0, 1]`. -/
theorem integral_mul_normalizedQuadratic_le_chord_add {c A r : ℝ}
    (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, t * normalizedQuadratic c A t ^ r)
      ≤ 1 / (c ^ 2 * ((2 * r + 1) * (2 * r + 2)))
        + r * (A - c ^ 2) * ∫ t in (0 : ℝ)..1, t ^ 3 * normalizedQuadratic c A t ^ (r - 1) := by
  have hrpos : 0 < r := by linarith
  have htwo : 0 < 2 * r := mul_pos (by norm_num) hrpos
  have hlinear : Continuous fun t : ℝ => t * normalizedQuadratic c A t ^ r := by
    simpa only [pow_one] using continuous_pow_mul_normalizedQuadratic_rpow c A 1 hrpos.le
  have hchord : Continuous fun t : ℝ => t * (1 - c * t) ^ (2 * r) :=
    continuous_id.mul ((continuous_rpow_const htwo.le).comp (by fun_prop))
  have hcubic : Continuous fun t : ℝ =>
      r * (A - c ^ 2) * (t ^ 3 * normalizedQuadratic c A t ^ (r - 1)) :=
    continuous_const.mul (continuous_pow_mul_normalizedQuadratic_rpow c A 3 (sub_nonneg.mpr hr))
  have hsplit : (∫ t in (0 : ℝ)..1, t * normalizedQuadratic c A t ^ r)
      ≤ (∫ t in (0 : ℝ)..1, t * (1 - c * t) ^ (2 * r))
        + ∫ t in (0 : ℝ)..1, r * (A - c ^ 2) * (t ^ 3 * normalizedQuadratic c A t ^ (r - 1)) := by
    rw [← intervalIntegral.integral_add (hchord.intervalIntegrable _ _)
      (hcubic.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on (by norm_num) (hlinear.intervalIntegrable _ _)
      ((hchord.add hcubic).intervalIntegrable _ _) ?_
    intro t ht
    have htChord : 0 ≤ 1 - c * t :=
      sub_nonneg.mpr ((mul_le_of_le_one_right hc.le ht.2).trans hc1)
    calc
      t * normalizedQuadratic c A t ^ r ≤
          t * ((1 - c * t) ^ (2 * r) +
            r * ((A - c ^ 2) * t ^ 2) * normalizedQuadratic c A t ^ (r - 1)) :=
        mul_le_mul_of_nonneg_left (normalizedQuadratic_rpow_le_chord_add hfeas htChord hr) ht.1
      _ = t * (1 - c * t) ^ (2 * r) +
            r * (A - c ^ 2) * (t ^ 3 * normalizedQuadratic c A t ^ (r - 1)) := by ring
  -- Enlarge the nonnegative chord integral to the endpoint where the chord vanishes.
  have hone : (1 : ℝ) ≤ 1 / c := by
    rw [le_div_iff₀ hc, one_mul]
    exact hc1
  have hrest : 0 ≤ ∫ t in (1 : ℝ)..1 / c, t * (1 - c * t) ^ (2 * r) := by
    refine intervalIntegral.integral_nonneg hone ?_
    intro t ht
    have htChord : 0 ≤ 1 - c * t := by
      have h := (le_div_iff₀ hc).mp ht.2
      linarith only [h]
    exact mul_nonneg (zero_le_one.trans ht.1) (Real.rpow_nonneg htChord _)
  have hchord_le : (∫ t in (0 : ℝ)..1, t * (1 - c * t) ^ (2 * r))
      ≤ 1 / (c ^ 2 * ((2 * r + 1) * (2 * r + 2))) := by
    rw [← intervalIntegral.integral_mul_rpow_one_sub_mul htwo hc,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hchord.intervalIntegrable 0 1) (hchord.intervalIntegrable 1 (1 / c))]
    linarith only [hrest]
  rw [intervalIntegral.integral_const_mul] at hsplit
  exact hsplit.trans (add_le_add hchord_le le_rfl)

end Real
