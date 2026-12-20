/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clarke derivatives of the absolute value

The Clarke directional derivative of the real absolute value in direction `d`
is `d` at positive points, `-d` at negative points and `|d|` at zero.
The corresponding Clarke differentials consist of the linear functionals with
slope `1`, slope `-1` and slope in `[-1, 1]`, respectively.
-/

public section

open Filter ContinuousLinearMap
open scoped ClarkeDirectionalDerivative ClarkeDifferential

private theorem lipschitzWith_one_abs : LipschitzWith 1 (abs : ℝ → ℝ) := by
  rw [show (abs : ℝ → ℝ) = norm from funext fun r ↦ (Real.norm_eq_abs r).symm]
  exact lipschitzWith_one_norm

/-- For `x > 0`, the Clarke directional derivative of `x ↦ |x|` in direction `d` is `d`. -/
theorem clarkeDirectionalDeriv_abs_pos (x d : ℝ) (hx : 0 < x) :
    absᵒ(x; d) = d := by
  let s : Set (ℝ × ℝ) := clarkeDirectionalDerivWithinDomain Set.univ d
  let l : Filter (ℝ × ℝ) := nhdsWithin ((x : ℝ), (0 : ℝ)) s
  have hl_ne : l.NeBot := wholeSpaceClarkePairFilter_neBot x d
  have hy_pos : ∀ᶠ p in l, 0 < p.1 := by
    have hmem : Prod.fst ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds ((x : ℝ), (0 : ℝ)) := by
      exact continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)
    exact nhdsWithin_le_nhds hmem
  have hstep_pos : ∀ᶠ p in l, 0 < p.1 + p.2 * d := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ p.1 + p.2 * d := by
      exact continuous_fst.add (continuous_snd.mul continuous_const)
    have hmem : (fun p : ℝ × ℝ ↦ p.1 + p.2 * d) ⁻¹' Set.Ioi (0 : ℝ) ∈
        nhds ((x : ℝ), (0 : ℝ)) := by
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using (Ioi_mem_nhds hx)
    exact nhdsWithin_le_nhds hmem
  have hquot_eq :
      (fun p : ℝ × ℝ ↦ (((abs (p.1 + p.2 * d) - abs p.1) / p.2 : ℝ) : EReal)) =ᶠ[l]
        fun _ ↦ ((d : ℝ) : EReal) := by
    -- Once both endpoints stay positive, the quotient collapses to the constant slope `d`.
    filter_upwards [hy_pos, hstep_pos, (self_mem_nhdsWithin : s ∈ l)] with p hp1 hp2 hs_mem
    have hp2_pos : 0 < p.2 := (mem_clarkeDirectionalDerivWithinDomain.mp
      (show p ∈ clarkeDirectionalDerivWithinDomain Set.univ d from hs_mem)).2.1
    have hp2_ne : p.2 ≠ 0 := ne_of_gt hp2_pos
    have hreal : (abs (p.1 + p.2 * d) - abs p.1) / p.2 = d := by
      rw [abs_of_pos hp2, abs_of_pos hp1]
      have hnum : p.1 + p.2 * d - p.1 = p.2 * d := by ring
      rw [hnum]
      exact mul_div_cancel_left₀ d hp2_ne
    exact congrArg (fun r : ℝ ↦ (r : EReal)) hreal
  rw [clarkeDirectionalDeriv_eq_limsup]
  simpa only [smul_eq_mul, EReal.coe_neg] using
    (Filter.limsup_congr hquot_eq).trans (@Filter.limsup_const _ _ _ l hl_ne (d : EReal))

/-- For `x < 0`, the Clarke directional derivative of `x ↦ |x|` in direction `d` is `-d`. -/
theorem clarkeDirectionalDeriv_abs_neg (x d : ℝ) (hx : x < 0) :
    absᵒ(x; d) = -d := by
  let s : Set (ℝ × ℝ) := clarkeDirectionalDerivWithinDomain Set.univ d
  let l : Filter (ℝ × ℝ) := nhdsWithin ((x : ℝ), (0 : ℝ)) s
  have hl_ne : l.NeBot := wholeSpaceClarkePairFilter_neBot x d
  have hy_neg : ∀ᶠ p in l, p.1 < 0 := by
    have hmem : Prod.fst ⁻¹' Set.Iio (0 : ℝ) ∈ nhds ((x : ℝ), (0 : ℝ)) := by
      exact continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx)
    exact nhdsWithin_le_nhds hmem
  have hstep_neg : ∀ᶠ p in l, p.1 + p.2 * d < 0 := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ p.1 + p.2 * d := by
      exact continuous_fst.add (continuous_snd.mul continuous_const)
    have hmem : (fun p : ℝ × ℝ ↦ p.1 + p.2 * d) ⁻¹' Set.Iio (0 : ℝ) ∈
        nhds ((x : ℝ), (0 : ℝ)) := by
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using (Iio_mem_nhds hx)
    exact nhdsWithin_le_nhds hmem
  have hquot_eq :
      (fun p : ℝ × ℝ ↦ (((abs (p.1 + p.2 * d) - abs p.1) / p.2 : ℝ) : EReal)) =ᶠ[l]
        fun _ ↦ ((-d : ℝ) : EReal) := by
    -- On the negative branch, both absolute values linearize with slope `-1`.
    filter_upwards [hy_neg, hstep_neg, (self_mem_nhdsWithin : s ∈ l)] with p hp1 hp2 hs_mem
    have hp2_pos : 0 < p.2 := (mem_clarkeDirectionalDerivWithinDomain.mp
      (show p ∈ clarkeDirectionalDerivWithinDomain Set.univ d from hs_mem)).2.1
    have hp2_ne : p.2 ≠ 0 := ne_of_gt hp2_pos
    have hreal : (abs (p.1 + p.2 * d) - abs p.1) / p.2 = -d := by
      rw [abs_of_neg hp2, abs_of_neg hp1]
      have hnum : -(p.1 + p.2 * d) - -p.1 = -(p.2 * d) := by ring
      rw [hnum, neg_div, mul_div_cancel_left₀ d hp2_ne]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) hreal
  rw [clarkeDirectionalDeriv_eq_limsup]
  simpa only [smul_eq_mul, EReal.coe_neg] using
    (Filter.limsup_congr hquot_eq).trans (@Filter.limsup_const _ _ _ l hl_ne ((-d : ℝ) : EReal))

/-- At `x = 0`, the Clarke directional derivative of `x ↦ |x|` in direction `d` is `|d|`. -/
theorem clarkeDirectionalDeriv_abs_zero (d : ℝ) :
    absᵒ(0; d) = |d| := by
  have hupper :
      absᵒ(0; d) ≤ ((|d| : ℝ) : EReal) := by
    -- The global `1`-Lipschitz bound gives the standard Clarke upper estimate.
    obtain ⟨_, hupper⟩ :=
      clarkeDirectionalDeriv_bounds_of_closedBallLipschitz abs 0 d 1
        ⟨1, by norm_num, lipschitzWith_one_abs.lipschitzOnWith⟩
    simpa [Real.norm_eq_abs] using hupper
  have hupperDini :
      upperDiniDirectionalDerivWithin Set.univ abs ⟨(0 : ℝ), by simp⟩ d = ((|d| : ℝ) : EReal) := by
    -- Along the constant base path `y = 0`, the one-sided quotient is already the constant `|d|`.
    rw [upperDiniDirectionalDerivWithin_eq_limsup]
    have hdomain :
        Set.Ioi (0 : ℝ) ∩ {t : ℝ | (0 : ℝ) + t • d ∈ Set.univ} = Set.Ioi (0 : ℝ) := by
      ext t
      simp
    rw [hdomain]
    have hquot_eq :
        (fun t : ℝ ↦ (((abs ((0 : ℝ) + t * d) - abs (0 : ℝ)) / t : ℝ) : EReal)) =ᶠ[
          nhdsWithin (0 : ℝ) (Set.Ioi 0)] fun _ ↦ ((|d| : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hreal : (abs ((0 : ℝ) + t * d) - abs (0 : ℝ)) / t = |d| := by
        rw [abs_zero, zero_add, sub_zero, abs_mul, abs_of_pos ht_pos]
        exact mul_div_cancel_left₀ |d| (ne_of_gt ht_pos)
      exact congrArg (fun r : ℝ ↦ (r : EReal)) hreal
    simpa only [smul_eq_mul] using
      (Filter.limsup_congr hquot_eq).trans (Filter.limsup_const ((|d| : ℝ) : EReal))
  have hlower :
      ((|d| : ℝ) : EReal) ≤ absᵒ(0; d) := by
    -- Compare the upper-Dini derivative with the Clarke derivative under local Lipschitz control.
    have hlocal : LocallyLipschitzWithinAt Set.univ abs ⟨(0 : ℝ), by simp⟩ := by
      refine ⟨1, Metric.closedBall (0 : ℝ) 1, ?_, lipschitzWith_one_abs.lipschitzOnWith⟩
      simpa using (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    have hcompare :
        upperDiniDirectionalDerivWithin Set.univ abs ⟨(0 : ℝ), by simp⟩ d ≤
          clarkeDirectionalDerivWithin Set.univ abs ⟨(0 : ℝ), by simp⟩ d :=
      upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin hlocal
    simpa [clarkeDirectionalDeriv] using
      (show ((|d| : ℝ) : EReal) ≤ clarkeDirectionalDerivWithin Set.univ abs ⟨(0 : ℝ), by simp⟩ d by
        rw [← hupperDini]
        exact hcompare)
  -- The lower and upper estimates meet at the common value `|d|`.
  exact le_antisymm hupper (by simpa using hlower)

/-- A scalar slope lies in `[-1, 1]` exactly when `ξ * d ≤ |d|` in every real direction. -/
lemma abs_zero_slope_iff_mem_Icc (ξ : ℝ) :
    (∀ d : ℝ, |d| ≥ ξ * d) ↔ ξ ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    -- Testing the inequality on the directions `1` and `-1` pins down the interval bounds.
    have hpos : ξ ≤ 1 := by
      simpa using h 1
    have hneg : -1 ≤ ξ := by
      have hneg' : 1 ≥ ξ * (-1 : ℝ) := by simpa using h (-1)
      linarith
    exact ⟨hneg, hpos⟩
  · intro h d
    -- Inside `[-1,1]`, the product `ξ * d` is controlled by `|ξ| * |d| ≤ |d|`.
    have hξabs : |ξ| ≤ 1 := by
      exact abs_le.mpr h
    calc
      ξ * d ≤ |ξ * d| := le_abs_self _
      _ = |ξ| * |d| := by rw [abs_mul]
      _ ≤ 1 * |d| := by
        exact mul_le_mul_of_nonneg_right hξabs (abs_nonneg d)
      _ = |d| := by ring

/-- For `x > 0`, the Clarke differential of `x ↦ |x|`
reduces to the singleton generated by the slope `1`. -/
theorem clarkeDifferential_abs_pos (x : ℝ) (hx : 0 < x) :
    (∂ᶜ abs) x = ({toSpanSingleton ℝ 1} : Set (StrongDual ℝ ℝ)) := by
  ext ξ
  constructor
  · intro hξ
    -- Reduce to the scalar slope `ξ 1` and test the domination inequality at `d = ±1`.
    have hξ' := hξ
    rw [← toSpanSingleton_apply_map_one ℝ ξ] at hξ'
    have hslope' := (mem_clarkeDifferential_real_iff abs x (ξ 1)).mp hξ'
    have hle : ξ 1 ≤ 1 := by
      have hleE : (((ξ 1 : ℝ)) : EReal) ≤ (((1 : ℝ)) : EReal) := by
        simpa [clarkeDirectionalDeriv_abs_pos x 1 hx] using hslope' 1
      exact_mod_cast hleE
    have hge : 1 ≤ ξ 1 := by
      have hnegE : (((ξ 1 * (-1 : ℝ) : ℝ)) : EReal) ≤ (((-1 : ℝ)) : EReal) := by
        simpa [clarkeDirectionalDeriv_abs_pos x (-1) hx, mul_comm] using hslope' (-1)
      have hneg : ξ 1 * (-1 : ℝ) ≤ -1 := by
        exact_mod_cast hnegE
      linarith
    have hξ1 : ξ 1 = 1 := le_antisymm hle hge
    rw [Set.mem_singleton_iff]
    calc
      ξ = toSpanSingleton ℝ (ξ 1) := (toSpanSingleton_apply_map_one ℝ ξ).symm
      _ = toSpanSingleton ℝ 1 := by rw [hξ1]
  · intro hξ
    rcases Set.mem_singleton_iff.mp hξ with rfl
    -- The slope functional with coefficient `1` satisfies the Clarke inequality exactly.
    rw [mem_clarkeDifferential_real_iff]
    intro d
    simp [clarkeDirectionalDeriv_abs_pos x d hx]

/-- For `x < 0`, the Clarke differential of `x ↦ |x|`
reduces to the singleton generated by the slope `-1`. -/
theorem clarkeDifferential_abs_neg (x : ℝ) (hx : x < 0) :
    (∂ᶜ abs) x = ({toSpanSingleton ℝ (-1)} : Set (StrongDual ℝ ℝ)) := by
  ext ξ
  constructor
  · intro hξ
    -- Reduce to the scalar slope `ξ 1` and test the negative-branch inequality at `d = ±1`.
    have hξ' := hξ
    rw [← toSpanSingleton_apply_map_one ℝ ξ] at hξ'
    have hslope' := (mem_clarkeDifferential_real_iff abs x (ξ 1)).mp hξ'
    have hle : ξ 1 ≤ -1 := by
      have hleE : (((ξ 1 : ℝ)) : EReal) ≤ (((-1 : ℝ)) : EReal) := by
        simpa [clarkeDirectionalDeriv_abs_neg x 1 hx] using hslope' 1
      exact_mod_cast hleE
    have hge : -1 ≤ ξ 1 := by
      have hnegE : (((ξ 1 * (-1 : ℝ) : ℝ)) : EReal) ≤ (((1 : ℝ)) : EReal) := by
        simpa [clarkeDirectionalDeriv_abs_neg x (-1) hx, mul_comm] using hslope' (-1)
      have hneg : ξ 1 * (-1 : ℝ) ≤ 1 := by
        exact_mod_cast hnegE
      linarith
    have hξ1 : ξ 1 = -1 := le_antisymm hle hge
    rw [Set.mem_singleton_iff]
    calc
      ξ = toSpanSingleton ℝ (ξ 1) := (toSpanSingleton_apply_map_one ℝ ξ).symm
      _ = toSpanSingleton ℝ (-1) := by rw [hξ1]
  · intro hξ
    rcases Set.mem_singleton_iff.mp hξ with rfl
    -- The slope functional with coefficient `-1` matches the negative branch derivative.
    rw [mem_clarkeDifferential_real_iff]
    intro d
    have hE : ((-d : ℝ) : EReal) ≤ ((-d : ℝ) : EReal) := le_rfl
    simpa [clarkeDirectionalDeriv_abs_neg x d hx] using hE

/-- At `x = 0`, the Clarke differential of `x ↦ |x|`
is the image of the interval `[-1, 1]` under the canonical scalar-to-dual embedding. -/
theorem clarkeDifferential_abs_zero :
    (∂ᶜ abs) 0 = toSpanSingleton ℝ '' Set.Icc (-1 : ℝ) 1 := by
  ext ξ
  constructor
  · intro hξ
    -- Evaluate `ξ` at `1` and recover interval membership from the scalar inequality.
    have hξ' := hξ
    rw [← toSpanSingleton_apply_map_one ℝ ξ] at hξ'
    have hslope : ∀ d : ℝ, |d| ≥ ξ 1 * d := by
      intro d
      have hslope' : (((ξ 1 * d : ℝ)) : EReal) ≤ (((|d| : ℝ)) : EReal) := by
        simpa [clarkeDirectionalDeriv_abs_zero, mul_comm] using
          (mem_clarkeDifferential_real_iff abs 0 (ξ 1)).mp hξ' d
      exact_mod_cast hslope'
    exact ⟨ξ 1, (abs_zero_slope_iff_mem_Icc (ξ 1)).mp hslope,
      toSpanSingleton_apply_map_one ℝ ξ⟩
  · rintro ⟨ξ, hξ, rfl⟩
    -- Any slope in `[-1,1]` gives a supporting affine functional at the origin.
    rw [mem_clarkeDifferential_real_iff]
    intro d
    have hd : ξ * d ≤ |d| := (abs_zero_slope_iff_mem_Icc ξ).mpr hξ d
    have hdE : (((ξ * d : ℝ)) : EReal) ≤ (((|d| : ℝ)) : EReal) := by
      exact_mod_cast hd
    simpa [clarkeDirectionalDeriv_abs_zero, mul_comm] using hdE

/-- The scalar slopes whose associated functionals lie in the Clarke differential at a positive
point are exactly `{1}`. -/
theorem clarkeDifferential_abs_pos_slopes (x : ℝ) (hx : 0 < x) :
    {ξ : ℝ | toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) x} = ({1} : Set ℝ) := by
  ext ξ
  change toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) x ↔ ξ ∈ ({1} : Set ℝ)
  rw [clarkeDifferential_abs_pos x hx, Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact toSpanSingleton_inj

/-- The scalar slopes whose associated functionals lie in the Clarke differential at a negative
point are exactly `{-1}`. -/
theorem clarkeDifferential_abs_neg_slopes (x : ℝ) (hx : x < 0) :
    {ξ : ℝ | toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) x} = ({-1} : Set ℝ) := by
  ext ξ
  change toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) x ↔ ξ ∈ ({-1} : Set ℝ)
  rw [clarkeDifferential_abs_neg x hx, Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact toSpanSingleton_inj

/-- At the origin, the scalar slopes whose associated functionals lie in the Clarke differential
form the interval `[-1, 1]`. -/
theorem clarkeDifferential_abs_zero_slopes :
    {ξ : ℝ | toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) 0} = Set.Icc (-1 : ℝ) 1 := by
  ext ξ
  change toSpanSingleton ℝ ξ ∈ (∂ᶜ abs) 0 ↔ ξ ∈ Set.Icc (-1 : ℝ) 1
  rw [mem_clarkeDifferential_real_iff]
  simpa only [clarkeDirectionalDeriv_abs_zero, EReal.coe_le_coe_iff] using
    abs_zero_slope_iff_mem_Icc ξ
