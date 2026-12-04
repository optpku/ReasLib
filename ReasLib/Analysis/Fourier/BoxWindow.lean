/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Function

/-!
# The Fourier transform of a box and its power spectrum

The indicator of `[-1, 1]` has Fourier transform `2 * sinc (2 * π * ξ)`.
Its convolution with itself is the triangular profile `max (2 - |x|) 0`,
obtained by measuring the overlap of two intervals. The squared modulus of
the inverse transform of the box is integrable, and its Fourier transform
is the same triangular profile.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

noncomputable section

open scoped FourierTransform RealInnerProductSpace Convolution

namespace Real

/-- The complex-valued indicator of the closed interval `[-1, 1]`. -/
def unitBox : ℝ → ℂ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))

/-- `unitBox` is `1` on `[-1, 1]`. -/
@[simp] theorem unitBox_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    unitBox x = 1 := by
  simp [unitBox, hx]

/-- `unitBox` vanishes off `[-1, 1]`. -/
@[simp] theorem unitBox_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    unitBox x = 0 := by
  simp [unitBox, hx]

/-- The pointwise formula for the unit box, equal to one on `[-1, 1]` and zero outside. -/
theorem unitBox_apply (x : ℝ) :
    unitBox x =
      if x ∈ Set.Icc (-1 : ℝ) 1 then
        (1 : ℂ)
      else
        0 := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left hx, unitBox_of_mem hx]
  · rw [ite_eq_right hx, unitBox_of_not_mem hx]

/-- The squared modulus of the inverse Fourier transform of `unitBox`,
embedded into `ℂ` via `Complex.ofReal`. -/
def unitBoxPowerSpectrum : ℝ → ℂ :=
  fun x ↦ Complex.ofReal (Complex.normSq ((𝓕⁻ unitBox) x))

/-- The complex-valued triangular ramp `x ↦ max (2 - |x|) 0`. -/
def triangleRamp : ℝ → ℂ :=
  fun x ↦ ((max (2 - |x|) 0 : ℝ) : ℂ)

/-- `triangleRamp` is the profile `2 - |x|` on `[-2, 2]`. -/
@[simp] theorem triangleRamp_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    triangleRamp x = ((2 - |x| : ℝ) : ℂ) := by
  rcases hx with ⟨hx₁, hx₂⟩
  have habs : |x| ≤ 2 := abs_le.2 ⟨hx₁, hx₂⟩
  simp [triangleRamp, max_eq_left (sub_nonneg.2 habs)]

/-- `triangleRamp` vanishes off `[-2, 2]`. -/
@[simp] theorem triangleRamp_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) 2) :
    triangleRamp x = 0 := by
  have habs : ¬ |x| ≤ 2 := by
    intro h
    exact hx (abs_le.1 h)
  simp [triangleRamp, max_eq_right (sub_nonpos.2 (le_of_not_ge habs))]

/-- The pointwise formula for `triangleRamp` on `[-2, 2]` and its
vanishing outside that interval. -/
theorem triangleRamp_eq_piecewise (x : ℝ) :
    triangleRamp x =
      if x ∈ Set.Icc (-2 : ℝ) 2 then
        ((2 - |x| : ℝ) : ℂ)
      else
        0 := by
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · rw [ite_eq_left hx, triangleRamp_of_mem hx]
  · rw [ite_eq_right hx, triangleRamp_of_not_mem hx]

/-- The unit box is Lebesgue integrable because it is constant on the finite interval `[-1, 1]`. -/
lemma integrable_unitBox : MeasureTheory.Integrable unitBox := by
  -- Restrict the constant function `1` to a finite-measure interval.
  refine (MeasureTheory.integrableOn_const (s := Set.Icc (-1 : ℝ) 1) ?_).integrable_indicator
    measurableSet_Icc
  simp [Real.volume_Icc]

/-- Membership of `x - t` in the unit interval is equivalent to membership of `t` in
`[x - 1, x + 1]`. -/
private lemma mem_unitBox_shift_iff {x t : ℝ} :
    x - t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (x - 1) (x + 1) := by
  constructor
  · intro h
    rcases h with ⟨h₁, h₂⟩
    constructor <;> linarith
  · intro h
    rcases h with ⟨h₁, h₂⟩
    constructor <;> linarith

/-- The product of two unit-box values in the convolution integrand is the indicator
of the overlap interval. -/
private lemma unitBox_mul_shift_eq_indicator (x t : ℝ) :
    unitBox t * unitBox (x - t) =
      (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1)).indicator (fun _ ↦ (1 : ℂ)) t := by
  -- Rewrite both factors into indicator form and match the shifted interval.
  by_cases h₁ : t ∈ Set.Icc (-1 : ℝ) 1
  · by_cases h₂ : t ∈ Set.Icc (x - 1) (x + 1)
    · have hxt : x - t ∈ Set.Icc (-1 : ℝ) 1 := (mem_unitBox_shift_iff).2 h₂
      simp [h₁, h₂, hxt]
    · have hxt : x - t ∉ Set.Icc (-1 : ℝ) 1 := by
        exact mt (mem_unitBox_shift_iff.mp) h₂
      simp [h₁, h₂, hxt]
  · by_cases h₂ : t ∈ Set.Icc (x - 1) (x + 1)
    · have hxt : x - t ∈ Set.Icc (-1 : ℝ) 1 := (mem_unitBox_shift_iff).2 h₂
      simp [h₁, h₂, hxt]
    · have hxt : x - t ∉ Set.Icc (-1 : ℝ) 1 := by
        exact mt (mem_unitBox_shift_iff.mp) h₂
      simp [h₁, h₂, hxt]

/-- For `0 ≤ x ≤ 2`, the overlap of the unit box and its translate by `x` is `[x - 1, 1]`. -/
private lemma unitBox_intersection_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (_hx₂ : x ≤ 2) :
    Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1) = Set.Icc (x - 1) 1 := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    rcases ht₂ with ⟨ht₂₁, ht₂₂⟩
    exact ⟨ht₂₁, ht₁.2⟩
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    constructor
    · have hleft : -1 ≤ t := by
        linarith
      exact ⟨hleft, ht₂⟩
    · have hright : t ≤ x + 1 := by
        linarith
      exact ⟨ht₁, hright⟩

/-- For `-2 ≤ x ≤ 0`, the overlap of the unit box and its translate by `x` is `[-1, x + 1]`. -/
private lemma unitBox_intersection_nonpos {x : ℝ} (hx₀ : x ≤ 0) (_hx₂ : -2 ≤ x) :
    Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1) = Set.Icc (-1 : ℝ) (x + 1) := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    rcases ht₂ with ⟨ht₂₁, ht₂₂⟩
    exact ⟨ht₁.1, ht₂₂⟩
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    constructor
    · have hright : t ≤ 1 := by
        linarith
      exact ⟨ht₁, hright⟩
    · have hleft : x - 1 ≤ t := by
        linarith
      exact ⟨hleft, ht₂⟩

/-- For `x > 2`, the unit box and its translate by `x` are disjoint. -/
private lemma unitBox_intersection_gt_two {x : ℝ} (hx : 2 < x) :
    Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1) = ∅ := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    have : x - 1 ≤ 1 := le_trans ht₂.1 ht₁.2
    linarith
  · intro ht
    simpa using ht

/-- For `x < -2`, the unit box and its translate by `x` are disjoint. -/
private lemma unitBox_intersection_lt_neg_two {x : ℝ} (hx : x < -2) :
    Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1) = ∅ := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht₁, ht₂⟩
    have : -1 ≤ x + 1 := le_trans ht₁.1 ht₂.2
    linarith
  · intro ht
    simpa using ht

/-- The Fourier transform of the unit box at `x` is `2 * Real.sinc (2 * Real.pi * x)`,
embedded into `ℂ`. -/
lemma fourier_unitBox (x : ℝ) :
    𝓕 unitBox x = (((2 * Real.sinc (2 * Real.pi * x)) : ℝ) : ℂ) := by
  let c : ℝ := -2 * Real.pi * x
  have hrewrite :
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • unitBox v) =
        ∫ v : ℝ in Set.Icc (-1 : ℝ) 1, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) := by
    -- Replace the indicator-valued function by a set integral over its support.
    calc
      ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • unitBox v =
          ∫ v : ℝ, (Set.Icc (-1 : ℝ) 1).indicator
            (fun v ↦ Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I)) v := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro v
            by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1 <;> simp [unitBox, hv, smul_eq_mul]
      _ = ∫ v : ℝ in Set.Icc (-1 : ℝ) 1, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc]
  by_cases hx : x = 0
  · -- At the origin the Fourier integral is just the interval length.
    subst hx
    rw [Real.fourier_real_eq_integral_exp_smul, hrewrite]
    norm_num [Real.sinc_zero]
  · have hc : c ≠ 0 := by
      dsimp [c]
      have hcoeff : (-2 * Real.pi : ℝ) ≠ 0 := by
        nlinarith [Real.pi_pos]
      exact mul_ne_zero hcoeff hx
    -- Rewrite the integral over the support and rescale it to the standard sinc integral.
    rw [Real.fourier_real_eq_integral_exp_smul, hrewrite]
    have hIcc :
        (∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp ((-2 * Real.pi * t * x : ℝ) * Complex.I)) =
          ∫ t in Set.Ioc (-1 : ℝ) 1, Complex.exp ((-2 * Real.pi * t * x : ℝ) * Complex.I) := by
      exact MeasureTheory.integral_Icc_eq_integral_Ioc
    rw [hIcc]
    have hIoc :
        (∫ t in Set.Ioc (-1 : ℝ) 1, Complex.exp ((-2 * Real.pi * t * x : ℝ) * Complex.I)) =
          ∫ t in (-1 : ℝ)..1, Complex.exp ((t * c : ℝ) * Complex.I) := by
      -- The interval integral uses the same set because `-1 ≤ 1`.
      simpa [c, Set.uIoc_of_le (show (-1 : ℝ) ≤ 1 by norm_num), mul_assoc, mul_left_comm,
        mul_comm] using
        (intervalIntegral.intervalIntegral_eq_integral_uIoc
          (f := fun t : ℝ ↦ Complex.exp ((t * c : ℝ) * Complex.I)) (-1) 1
          MeasureTheory.volume).symm
    rw [hIoc]
    have hrescale :
        (∫ t in (-1 : ℝ)..1, Complex.exp ((t * c : ℝ) * Complex.I)) =
          c⁻¹ • ∫ u in -c..c, Complex.exp (u * Complex.I) := by
      simpa [c, mul_assoc] using
        (intervalIntegral.integral_comp_mul_right
          (f := fun u : ℝ ↦ Complex.exp (u * Complex.I)) (a := -1) (b := 1) (c := c) hc)
    have hscale : (c⁻¹ : ℝ) * (2 * c * Real.sinc c) = 2 * Real.sinc c := by
      field_simp [hc]
    calc
      ∫ t in (-1 : ℝ)..1, Complex.exp ((t * c : ℝ) * Complex.I)
          = c⁻¹ • ∫ u in -c..c, Complex.exp (u * Complex.I) := hrescale
      _ = (((2 * Real.sinc c) : ℝ) : ℂ) := by
          rw [integral_exp_mul_I_eq_sinc]
          simpa [smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using
            congrArg Complex.ofReal hscale
      _ = (((2 * Real.sinc (2 * Real.pi * x)) : ℝ) : ℂ) := by
          simp [c, Real.sinc_neg, mul_assoc, mul_left_comm, mul_comm]

/-- The triangular ramp is the Lebesgue self-convolution of the unit box with complex multiplication. -/
lemma triangleRamp_eq_unitBox_convolution :
    triangleRamp =
      unitBox ⋆[ContinuousLinearMap.mul ℂ ℂ] unitBox := by
  ext x
  rw [MeasureTheory.convolution_mul]
  have hintegrand :
      (fun t : ℝ ↦ unitBox t * unitBox (x - t)) =
        (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1)).indicator (fun _ ↦ (1 : ℂ)) := by
    -- The product of the two indicators records the overlap interval.
    funext t
    simpa using unitBox_mul_shift_eq_indicator x t
  rw [hintegrand]
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · -- Inside `[-2,2]` the overlap interval has length `2 - |x|`.
    rw [triangleRamp_of_mem hx]
    rcases hx with ⟨hx₁, hx₂⟩
    by_cases hx₀ : 0 ≤ x
    · rw [unitBox_intersection_nonneg hx₀ hx₂,
        MeasureTheory.integral_indicator_const (e := (1 : ℂ)) (s_meas := measurableSet_Icc)]
      have hnonneg' : 0 ≤ 1 - (x - 1) := by linarith
      simp [abs_of_nonneg hx₀, Real.volume_real_Icc, max_eq_left hnonneg']
      ring_nf
    · have hx₀' : x ≤ 0 := le_of_not_ge hx₀
      rw [unitBox_intersection_nonpos hx₀' hx₁,
        MeasureTheory.integral_indicator_const (e := (1 : ℂ)) (s_meas := measurableSet_Icc)]
      have hnonneg : 0 ≤ x + 1 + 1 := by linarith
      simp [abs_of_nonpos hx₀', Real.volume_real_Icc]
      rw [max_eq_left hnonneg]
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_add]
      have htwo : (2 : ℂ) = 1 + 1 := by norm_num
      simpa [htwo, add_assoc, add_left_comm, add_comm]
  · -- Outside `[-2,2]` the two intervals do not overlap, so the convolution vanishes.
    rw [triangleRamp_of_not_mem hx]
    rw [MeasureTheory.integral_indicator_const (e := (1 : ℂ))
      (s_meas := measurableSet_Icc.inter measurableSet_Icc)]
    have houtside : x < -2 ∨ 2 < x := by
      by_contra h
      push Not at h
      exact hx ⟨h.1, h.2⟩
    rcases houtside with hlt | hgt
    ·
      rw [unitBox_intersection_lt_neg_two hlt]
      simp
    ·
      rw [unitBox_intersection_gt_two hgt]
      simp

/-- The unit-box power spectrum at `x` is `4 * Real.sinc (2 * Real.pi * x) ^ 2`,
embedded into `ℂ`. -/
lemma unitBoxPowerSpectrum_apply (x : ℝ) :
    unitBoxPowerSpectrum x =
      (((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ) := by
  -- Rewrite the inverse Fourier transform using the explicit sinc formula.
  rw [unitBoxPowerSpectrum, Real.fourierInv_eq_fourier_neg,
    fourier_unitBox (-x)]
  have hsinc :
      Real.sinc (2 * Real.pi * -x) = Real.sinc (2 * Real.pi * x) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using Real.sinc_neg (2 * Real.pi * x)
  simp [Complex.normSq_ofReal]
  ring

/-- The unit-box power spectrum is the Fourier transform of the triangular ramp. -/
lemma unitBoxPowerSpectrum_eq_fourier_triangleRamp :
    unitBoxPowerSpectrum = 𝓕 triangleRamp := by
  ext x
  -- Combine the self-convolution identity with the Fourier convolution theorem.
  rw [unitBoxPowerSpectrum_apply x, triangleRamp_eq_unitBox_convolution]
  have hconv :
      𝓕 (unitBox ⋆[ContinuousLinearMap.mul ℂ ℂ] unitBox) x =
        𝓕 unitBox x * 𝓕 unitBox x :=
    Real.fourier_mul_convolution_eq integrable_unitBox integrable_unitBox x
  rw [hconv]
  simp [fourier_unitBox, Complex.ofReal_mul]
  ring

/-- The triangular ramp is even. -/
lemma triangleRamp_even (x : ℝ) : triangleRamp (-x) = triangleRamp x := by
  -- The formula only depends on `|x|`.
  simp [triangleRamp, abs_neg]

/-- The complex-valued triangular ramp is continuous. -/
lemma continuous_triangleRamp : Continuous triangleRamp := by
  -- Compose the real ramp profile with `Complex.ofReal`.
  have hcont : Continuous (fun x : ℝ ↦ max (2 - |x|) 0) := by
    fun_prop
  change Continuous (fun x : ℝ ↦ Complex.ofReal (max (2 - |x|) 0))
  exact Complex.continuous_ofReal.comp hcont

/-- The triangular ramp has compact support contained in `[-2, 2]`. -/
lemma hasCompactSupport_triangleRamp : HasCompactSupport triangleRamp := by
  -- Outside `[-2,2]` the explicit formula vanishes, so the support stays in that compact interval.
  have hsubset : tsupport triangleRamp ⊆ Set.Icc (-2 : ℝ) 2 := by
    rw [tsupport]
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hnot
    exact hx (by simpa [triangleRamp_of_not_mem hnot])
  exact (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).of_isClosed_subset
    (isClosed_tsupport triangleRamp) hsubset

/-- The triangular ramp is Lebesgue integrable. -/
lemma integrable_triangleRamp : MeasureTheory.Integrable triangleRamp := by
  -- A continuous compactly supported function is integrable.
  exact continuous_triangleRamp.integrable_of_hasCompactSupport hasCompactSupport_triangleRamp

/-- The norm of the squared-sinc profile `4 * Real.sinc (2 * Real.pi * x) ^ 2`
is bounded by the integrable majorant `16 * (1 + x ^ 2)⁻¹`. -/
private lemma unitBoxPowerSpectrum_bound (x : ℝ) :
    ‖((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))‖ ≤ 16 * (1 + x ^ 2)⁻¹ := by
  -- Separate the bounded region `|x| ≤ 1` from the decay region `|x| > 1`.
  have hnorm :
      ‖((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))‖ =
        4 * |Real.sinc (2 * Real.pi * x)| ^ 2 := by
    have hnonneg : 0 ≤ 4 * Real.sinc (2 * Real.pi * x) ^ 2 := by positivity
    simpa [RCLike.norm_ofReal, abs_of_nonneg hnonneg, sq_abs]
  rw [hnorm]
  by_cases hx : |x| ≤ 1
  · have hsinc : |Real.sinc (2 * Real.pi * x)| ^ 2 ≤ 1 := by
      have h := Real.abs_sinc_le_one (2 * Real.pi * x)
      have hsq := mul_self_le_mul_self (abs_nonneg _) h
      simpa [pow_two] using hsq
    have hxsq : x ^ 2 ≤ 1 := by
      have hsq := mul_self_le_mul_self (abs_nonneg x) hx
      have : |x| ^ 2 ≤ 1 := by simpa [pow_two] using hsq
      simpa [sq_abs] using this
    have hden : 1 + x ^ 2 ≤ 2 := by
      nlinarith
    have hinv : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
      simpa [one_div] using
        (one_div_le_one_div_of_le (show 0 < 1 + x ^ 2 by positivity) hden)
    nlinarith
  · have hxgt : 1 < |x| := by linarith
    have hxne : x ≠ 0 := by
      exact abs_ne_zero.mp (ne_of_gt (by linarith : 0 < |x|))
    have hyne : 2 * Real.pi * x ≠ 0 := by
      exact mul_ne_zero (by positivity) hxne
    have hsinc_abs :
        |Real.sinc (2 * Real.pi * x)| ≤ |2 * Real.pi * x|⁻¹ := by
      calc
        |Real.sinc (2 * Real.pi * x)| =
            |Real.sin (2 * Real.pi * x) / (2 * Real.pi * x)| := by
              rw [Real.sinc_of_ne_zero hyne]
        _ = |Real.sin (2 * Real.pi * x)| / |2 * Real.pi * x| := by
              rw [abs_div]
        _ ≤ 1 / |2 * Real.pi * x| := by
              gcongr
              exact Real.abs_sin_le_one (2 * Real.pi * x)
        _ = |2 * Real.pi * x|⁻¹ := by rw [one_div]
    have hscale : |x| ≤ |2 * Real.pi * x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]
      have hcoeff : 1 ≤ 2 * Real.pi := by
        nlinarith [Real.pi_gt_three]
      nlinarith [abs_nonneg x]
    have hinv_scale : |2 * Real.pi * x|⁻¹ ≤ |x|⁻¹ := by
      exact inv_anti₀ (by linarith : 0 < |x|) hscale
    have hsinc_sq : |Real.sinc (2 * Real.pi * x)| ^ 2 ≤ |x|⁻¹ ^ 2 := by
      have hsinc_abs' : |Real.sinc (2 * Real.pi * x)| ≤ |x|⁻¹ := hsinc_abs.trans hinv_scale
      have hsq := mul_self_le_mul_self (abs_nonneg _) hsinc_abs'
      simpa [pow_two] using hsq
    have hxsq : 1 ≤ x ^ 2 := by
      have hsq : 1 * 1 < |x| * |x| := by
        nlinarith
      have : 1 < |x| ^ 2 := by simpa [pow_two] using hsq
      simpa [sq_abs] using le_of_lt this
    have hden : 1 + x ^ 2 ≤ 4 * x ^ 2 := by
      nlinarith
    have hinv_den : (4 * x ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ := by
      exact inv_anti₀ (by positivity : 0 < 1 + x ^ 2) hden
    have hrewriteAbs : |x|⁻¹ ^ 2 = (x ^ 2)⁻¹ := by
      have habsne : |x| ≠ 0 := abs_ne_zero.mpr hxne
      field_simp [habsne, hxne]
      rw [sq_abs]
    have hrewrite : 4 * |x|⁻¹ ^ 2 = 16 * (4 * x ^ 2)⁻¹ := by
      rw [hrewriteAbs]
      field_simp [hxne]
      ring
    calc
      4 * |Real.sinc (2 * Real.pi * x)| ^ 2 ≤ 4 * |x|⁻¹ ^ 2 := by
        gcongr
      _ = 16 * (4 * x ^ 2)⁻¹ := hrewrite
      _ ≤ 16 * (1 + x ^ 2)⁻¹ := by
        gcongr

/-- The unit-box power spectrum is Lebesgue integrable. -/
lemma integrable_unitBoxPowerSpectrum :
    MeasureTheory.Integrable unitBoxPowerSpectrum := by
  -- Use the explicit `sinc²` formula and dominate it by `(1 + x²)⁻¹`.
  have hmajor : MeasureTheory.Integrable (fun x : ℝ ↦ (16 : ℝ) * (1 + x ^ 2)⁻¹) := by
    simpa using integrable_inv_one_add_sq.const_mul (16 : ℝ)
  have hmeas :
      MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ ↦ ((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))) := by
    have hcont :
        Continuous (fun x : ℝ ↦ ((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))) := by
      refine Complex.continuous_ofReal.comp ?_
      fun_prop
    exact hcont.aestronglyMeasurable
  have hsincInt :
      MeasureTheory.Integrable
        (fun x : ℝ ↦ ((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))) := by
    refine MeasureTheory.Integrable.mono' hmajor hmeas ?_
    exact Filter.Eventually.of_forall unitBoxPowerSpectrum_bound
  have hEq :
      (fun x : ℝ ↦ ((((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ))) =
        unitBoxPowerSpectrum := by
    funext x
    symm
    exact unitBoxPowerSpectrum_apply x
  rw [← hEq]
  exact hsincInt

/-- The Fourier transform of the squared modulus of the inverse Fourier transform of the unit box
is the triangular ramp, with the squared modulus embedded into `ℂ`. -/
theorem fourier_unitBoxPowerSpectrum :
    𝓕 unitBoxPowerSpectrum = triangleRamp := by
  -- Identify the power spectrum as `𝓕 triangleRamp`, then use the evenness of
  -- `triangleRamp` to replace `𝓕` by `𝓕⁻` before applying Fourier inversion.
  have hFourierEq : 𝓕 triangleRamp = 𝓕⁻ triangleRamp := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    ext x
    simpa using (triangleRamp_even x).symm
  have hSource : MeasureTheory.Integrable (𝓕 triangleRamp) := by
    simpa [unitBoxPowerSpectrum_eq_fourier_triangleRamp] using
      integrable_unitBoxPowerSpectrum
  calc
    𝓕 unitBoxPowerSpectrum = 𝓕 (𝓕 triangleRamp) := by
      rw [unitBoxPowerSpectrum_eq_fourier_triangleRamp]
    _ = 𝓕 (𝓕⁻ triangleRamp) := by
      rw [hFourierEq]
    _ = triangleRamp := by
      simpa using
        Continuous.fourier_fourierInv_eq continuous_triangleRamp integrable_triangleRamp hSource

end Real
