/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import ReasLib.Analysis.Fourier.Decay
import ReasLib.Analysis.Fourier.Dilation
import ReasLib.Analysis.Fourier.BoxWindow
public import ReasLib.Analysis.Fourier.ExponentialKernel
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The unit window for an exponential majorant

The two analytic pieces of the window are restrictions of the same
meromorphic family. Translation through one period identifies both
outer endpoints with the zero of the correction at the origin.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Complex ComplexConjugate MeasureTheory
open scoped FourierTransform ContDiff

namespace ExponentialKernel

/-- Fourier data supported on the unit interval on each side of zero. -/
def window (ν ε : ℝ) (t : ℝ) : ℂ :=
  if t ∈ Icc (-1 : ℝ) 1 then combination ν ε 1 t.sign t else 0

variable {ν : ℝ} (ε : ℝ)

theorem combination.analyticAt_real (hν : ν ≠ 0) (a b : ℂ) (t : ℝ) :
    AnalyticAt ℂ (combination ν ε a b) (t : ℂ) := by
  have h : (t : ℂ).im ≠ -ν / (2 * π) := by rw [ofReal_im]; exact (div_ne_zero (neg_ne_zero.mpr hν) (by positivity)).symm
  exact (analyticAt_const.mul (Phi_circ.analyticAt_of_im_ne_pole _ _ _ h)).add
    (analyticAt_const.mul (Phi_star.analyticAt_of_im_ne_pole _ _ _ h))

theorem combination.analyticOn_real (hν : ν ≠ 0) (a b : ℂ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ combination ν ε a b t) univ :=
  fun t _ ↦ ((combination.analyticAt_real ε hν a b t).restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt t)

/-- At either end of the unit window one whole period cancels out. -/
theorem combination.sub_one (ν : ℝ) (z : ℂ) (h : -2 * π * I * z + ν ≠ 0)
    (h' : -2 * π * I * (z - 1) + ν ≠ 0) :
    combination ν ε 1 (-1) (z - 1) = -Phi_star ν ε z := by
  have hc := Phi_circ.periodic ν ε z 1
  have hs := Phi_star.sub_int ν ε z 1 h (by simpa using h')
  simp only [Int.cast_one] at hc hs
  rw [combination, hc, hs]
  ring

theorem combination.add_one (ν : ℝ) (z : ℂ) (h : -2 * π * I * z + ν ≠ 0)
    (h' : -2 * π * I * (z + 1) + ν ≠ 0) :
    combination ν ε 1 1 (z + 1) = Phi_star ν ε z := by
  have hc := Phi_circ.periodic ν ε z (-1)
  have hs := Phi_star.sub_int ν ε z (-1) h (by simpa using h')
  simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hc hs
  rw [combination, hc, hs]
  ring

theorem window_left (ν : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    window ν ε t = combination ν ε 1 (-1) t := by
  rw [window, ite_eq_left ⟨ht.1, ht.2.trans zero_le_one⟩]
  rcases ht.2.eq_or_lt with rfl | h
  · simp [combination]
  · simp [Real.sign_of_neg h]

theorem window_right (ν : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    window ν ε t = combination ν ε 1 1 t := by
  rw [window, ite_eq_left ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans ht.1, ht.2⟩]
  rcases ht.1.eq_or_lt with rfl | h
  · simp [combination]
  · simp [Real.sign_of_pos h]

theorem window_zero (ν : ℝ) : window ν ε 0 = Phi_circ ν ε 0 := by simp [window, combination]

theorem window_endpoints (hν : ν ≠ 0) : window ν ε (-1) = 0 ∧ window ν ε 1 = 0 := by
  have hn (t : ℝ) : -2 * π * I * (t : ℂ) + ν ≠ 0 :=
    fun he ↦ hν (by simpa only [w_re, ofReal_im, mul_zero, zero_add, zero_re] using congrArg re he)
  rw [window_left ε ν (by simp), window_right ε ν (by simp)]
  constructor
  · simpa using combination.sub_one ε ν 0 (by simpa using hn 0) (by simpa using hn (-1))
  · simpa using combination.add_one ε ν 0 (by simpa using hn 0) (by simpa using hn 1)

theorem contDiffOn_window_left (hν : ν ≠ 0) :
    ContDiffOn ℝ ω (window ν ε) (Icc (-1) 0) := by
  refine ContDiffOn.congr ?_ fun _ ht ↦ window_left ε ν ht
  exact ((combination.analyticOn_real ε hν 1 (-1)).mono (subset_univ _)).contDiffOn (uniqueDiffOn_Icc (by norm_num))

theorem contDiffOn_window_right (hν : ν ≠ 0) :
    ContDiffOn ℝ ω (window ν ε) (Icc 0 1) := by
  refine ContDiffOn.congr ?_ fun _ ht ↦ window_right ε ν ht
  exact ((combination.analyticOn_real ε hν 1 1).mono (subset_univ _)).contDiffOn (uniqueDiffOn_Icc (by norm_num))

theorem window_outside (hν : ν ≠ 0) {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : window ν ε t = 0 := by
  rcases eq_or_ne t (-1) with rfl | h₁
  · exact (window_endpoints ε hν).1
  rcases eq_or_ne t 1 with rfl | h₂
  · exact (window_endpoints ε hν).2
  exact ite_eq_right fun h ↦ ht ⟨lt_of_le_of_ne h.1 h₁.symm, lt_of_le_of_ne h.2 h₂⟩

theorem continuous_window (hν : ν ≠ 0) : Continuous (window ν ε) := by
  rw [← continuousOn_univ, show (univ : Set ℝ) = Icc (-1) 1 ∪ (Ioo (-1) 1)ᶜ by
    ext t; simp only [mem_univ, mem_union, mem_Icc, mem_compl_iff, mem_Ioo]; grind]
  rw [continuousOn_union_iff_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl]
  refine ⟨?_, continuousOn_const.congr (fun _ ht ↦ window_outside ε hν ht)⟩
  rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one,
    continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  exact ⟨(contDiffOn_window_left ε hν).continuousOn, (contDiffOn_window_right ε hν).continuousOn⟩

theorem hasCompactSupport_window (ν : ℝ) : HasCompactSupport (window ν ε) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (fun _ ht ↦ ite_eq_right ht)

theorem integrable_window (hν : ν ≠ 0) : Integrable (window ν ε) :=
  (continuous_window ε hν).integrable_of_hasCompactSupport (hasCompactSupport_window ε ν)


theorem window_conj (ν t : ℝ) : window ν ε (-t) = conj (window ν ε t) := by
  have hc := Phi_circ_conj_neg ν ε t
  have hs := Phi_star_conj_neg ν ε t
  rw [conj_ofReal] at hc hs
  have hm : -t ∈ Icc (-1 : ℝ) 1 ↔ t ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simp only [window, hm, combination, ofReal_neg, Real.sign_neg, hc, hs]
  split <;> simp

theorem fourier_real (ν x : ℝ) : (𝓕 (window ν ε) x).im = 0 :=
  Real.fourier_im_eq_zero (window_conj ε ν) x

theorem sub_window (ν η t : ℝ) :
    window ν ε t - window ν η t = ((ε - η) / 2 : ℂ) * ↑(max (1 - |t|) 0) := by
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · have hk : Real.sign t * t = |t| := by
      rcases lt_trichotomy t 0 with h | rfl | h
      · rw [Real.sign_of_neg h, neg_one_mul, abs_of_neg h]
      · simp
      · rw [Real.sign_of_pos h, one_mul, abs_of_pos h]
    rw [window, window, ite_eq_left ht, ite_eq_left ht,
      max_eq_left (sub_nonneg.mpr (abs_le.mpr ht)), ← hk]
    unfold combination Phi_circ Phi_star B
    push_cast
    field_simp
    ring
  · have hn : 1 ≤ |t| := le_of_not_ge fun he ↦ ht (abs_le.mp he)
    rw [window, window, ite_eq_right ht, ite_eq_right ht, max_eq_right (sub_nonpos.mpr hn)]
    simp

/-- The gap of two tilted approximations is independent of the decay parameter. -/
theorem sub_fourier_window (hν : ν ≠ 0) (η x : ℝ) :
    𝓕 (window ν ε) x - 𝓕 (window ν η) x =
      ((ε - η) / 2 : ℂ) * (Real.sinc (π * x) : ℂ) ^ 2 := by
  rw [← Real.fourier_sub_apply (integrable_window ε hν) (integrable_window η hν)]
  simp_rw [sub_window]
  rw [Real.fourier_const_mul_apply, Real.fourier_tent]

theorem fourier_gap (hν : ν ≠ 0) (x : ℝ) :
    𝓕 (window ν 1) x - 𝓕 (window ν (-1)) x = (Real.sinc (π * x) : ℂ) ^ 2 := by
  rw [sub_fourier_window 1 hν]
  push_cast
  ring

end ExponentialKernel
