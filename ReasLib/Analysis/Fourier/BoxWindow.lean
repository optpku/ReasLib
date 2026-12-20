/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Interval
import ReasLib.Analysis.Fourier.Decay
import ReasLib.Analysis.Fourier.Dilation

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

/-- The unit box is the symmetric cutoff of radius one. -/
lemma fourier_unitBox (x : ℝ) :
    𝓕 unitBox x = (((2 * Real.sinc (2 * Real.pi * x)) : ℝ) : ℂ) := by
  simpa [unitBox, smul_eq_mul] using FourierTransform.fourier_Icc_const zero_le_one (1 : ℂ) x

/-- Measure the overlap of two intervals in a single formula, including
disjoint intervals, where the positive part is zero. -/
lemma triangleRamp_eq_unitBox_convolution :
    triangleRamp = unitBox ⋆[ContinuousLinearMap.mul ℂ ℂ] unitBox := by
  ext1 x
  rw [MeasureTheory.convolution_mul]
  have he : (fun t ↦ unitBox t * unitBox (x - t)) =
      (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (x - 1) (x + 1)).indicator (fun _ ↦ (1 : ℂ)) := by
    ext1 t
    have hm : x - t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (x - 1) (x + 1) := by
      simp only [Set.mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    simp only [unitBox, Set.indicator, Set.mem_inter_iff, hm]
    split_ifs <;> simp_all
  rw [he, Set.Icc_inter_Icc, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc, Complex.real_smul, mul_one, triangleRamp]
  have h : min 1 (x + 1) - max (-1) (x - 1) = 2 - |x| := by
    rcases le_total 0 x with h | h
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg h]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos h]
      ring
  rw [h]

/-- The unit-box power spectrum at `x` is `4 * Real.sinc (2 * Real.pi * x) ^ 2`,
embedded into `ℂ`. -/
lemma unitBoxPowerSpectrum_apply (x : ℝ) :
    unitBoxPowerSpectrum x =
      (((4 * Real.sinc (2 * Real.pi * x) ^ 2) : ℝ) : ℂ) := by
  rw [unitBoxPowerSpectrum, Real.fourierInv_eq_fourier_neg, fourier_unitBox]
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
lemma hasCompactSupport_triangleRamp : HasCompactSupport triangleRamp :=
  HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    (fun _ ht ↦ triangleRamp_of_not_mem ht)

/-- The triangular ramp is Lebesgue integrable. -/
lemma integrable_triangleRamp : MeasureTheory.Integrable triangleRamp := by
  -- A continuous compactly supported function is integrable.
  exact continuous_triangleRamp.integrable_of_hasCompactSupport hasCompactSupport_triangleRamp

/-- The unit-box power spectrum is Lebesgue integrable. -/
lemma integrable_unitBoxPowerSpectrum :
    MeasureTheory.Integrable unitBoxPowerSpectrum := by
  rw [unitBoxPowerSpectrum_eq_fourier_triangleRamp]
  refine integrable_fourier_of_div_sq (C := 1 / π ^ 2) integrable_triangleRamp fun u hu ↦ ?_
  rw [← unitBoxPowerSpectrum_eq_fourier_triangleRamp, unitBoxPowerSpectrum_apply,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sinc_of_ne_zero
      (by positivity : 2 * π * u ≠ 0)]
  have h := Real.sin_sq_le_one (2 * π * u)
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The tent of radius one. Its Fourier transform is a squared sinc. -/
theorem fourier_tent (x : ℝ) :
    𝓕 (fun t : ℝ ↦ (↑(max (1 - |t|) 0) : ℂ)) x = (Real.sinc (π * x) : ℂ) ^ 2 := by
  have h : (fun t : ℝ ↦ (↑(max (1 - |t|) 0) : ℂ)) =
      (fun t : ℝ ↦ (1/2 : ℂ) * triangleRamp (2 * t)) := by
    ext1 t
    rw [triangleRamp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show 2 - 2 * |t| = 2 * (1 - |t|) by ring,
      show max (2 * (1 - |t|)) 0 = 2 * max (1 - |t|) 0 by
        rw [mul_max_of_nonneg _ _ zero_le_two, mul_zero]]
    push_cast
    ring
  rw [h, Real.fourier_const_mul_apply, Real.fourier_comp_mul _ (by norm_num : (2 : ℝ) ≠ 0),
    ← unitBoxPowerSpectrum_eq_fourier_triangleRamp, unitBoxPowerSpectrum_apply,
    show 2 * π * (x / 2) = π * x by ring, Complex.real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  ring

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
