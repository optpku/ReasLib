/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Fourier.ExponentialWindow
import ReasLib.Analysis.Complex.RectangularContour.HorizontalShift
import ReasLib.Analysis.Meromorphic.SimplePole

/-!
# Contour shift for the truncated exponential

We put the internal vertical edge at 1/2 so it misses the entire pole
lattice. The two halves of the window then give three rectangles, one
of which may cross the pole with real part zero. All internal edges
cancel at finite height. The identity works in both directions.
-/

open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform

noncomputable section
namespace ExponentialKernel

def wave (x : ℝ) (z : ℂ) : ℂ := Complex.exp (-2 * π * I * z * x)

theorem wave_add (x : ℝ) (w z : ℂ) : wave x (w + z) = wave x w * wave x z := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  ring

theorem wave_axis (x t : ℝ) : wave x (t * I) = ↑(Real.exp (2 * π * x * t)) := by
  rw [wave, ofReal_exp]
  congr 1
  push_cast
  ring_nf
  simp

theorem norm_wave (x : ℝ) (z : ℂ) : ‖wave x z‖ = Real.exp (2 * π * x * z.im) := by
  rw [wave, Complex.norm_exp]
  congr 1
  simp
  ring

private theorem wave_pole (x ν : ℝ) : wave x (pole ν 0) = ↑(Real.exp (-ν * x)) := by
  rw [wave, ofReal_exp]
  congr 1
  simp only [pole, Int.cast_zero, zero_sub, ofReal_mul, ofReal_neg]
  field_simp
  ring_nf
  simp

theorem wave_difference (x : ℝ) :
    2 - wave x (-1) - wave x 1 = 4 * (Real.sin (π * x) : ℂ) ^ 2 := by
  rw [wave, wave,
    show -2 * (π : ℂ) * I * -1 * x = ↑(2 * π * x) * I by push_cast; ring,
    show -2 * (π : ℂ) * I * 1 * x = -↑(2 * π * x) * I by push_cast; ring]
  rw [show ∀ (z : ℂ), (2 : ℂ) - Complex.exp (z * I) - Complex.exp (-z * I) =
      4 * Complex.sin (z / 2) ^ 2 from fun z ↦ by
    rw [sub_sub, ← Complex.two_cos, show z = 2 * (z / 2) by ring, Complex.cos_two_mul]
    ring_nf; linear_combination -4 * Complex.sin_sq_add_cos_sq (z * (1 / 2))]
  simp
  ring_nf

/-- Fourier integrand of one analytic piece. -/
def piece (ν ε x : ℝ) (a b : ℂ) (z : ℂ) := combination ν ε a b z * wave x z

variable (ν ε x : ℝ) (a b : ℂ)

theorem piece.meromorphic : Meromorphic (piece ν ε x a b) :=
  fun z ↦ (combination.meromorphic ν ε a b z).mul
    (show AnalyticAt ℂ (wave x) z by unfold wave; fun_prop).meromorphicAt

theorem piece.poles (z : ℂ) :
    meromorphicOrderAt (piece ν ε x a b) z < 0 ↔ ∃ n, z = pole ν n ∧ a ≠ n * b := by
  rw [← combination.poles]
  have h : piece ν ε x a b = wave x * combination ν ε a b := funext fun w ↦ mul_comm _ _
  rw [h, meromorphicOrderAt_mul_of_ne_zero (g := wave x)
    (by unfold wave; fun_prop) (Complex.exp_ne_zero _)]

theorem piece.residue (n : ℤ) : _root_.residue (piece ν ε x a b) (pole ν n) =
    (a - n * b) * I / (2 * π) * wave x (pole ν n) := by
  apply (piece.meromorphic ν ε x a b _).residue_eq_of_tendsto
  have h : ContinuousAt (wave x) (pole ν n) := by unfold wave; fun_prop
  refine ((combination.tendsto ν ε a b n).mul h.continuousWithinAt.tendsto).congr ?_
  intro z
  rw [piece, mul_assoc]

theorem piece.continuous_real (hν : ν ≠ 0) : Continuous (fun t : ℝ ↦ piece ν ε x a b t) := by
  have hc := continuousOn_univ.mp (combination.analyticOn_real ε hν a b).continuousOn
  exact hc.mul (show Continuous (fun t : ℝ ↦ wave x t) by unfold wave; fun_prop)

theorem piece.intervalIntegrable_vertical {r : ℝ} (hr : ∀ n : ℤ, r ≠ n) (y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ piece ν ε x a b (r + t * I)) volume 0 y := by
  apply MeromorphicOn.intervalIntegrable_vertical
    (U := univ) (fun z _ ↦ piece.meromorphic ν ε x a b z) (by simp)
  intro t _
  rw [← not_lt, piece.poles]
  rintro ⟨n, hn, _⟩
  exact hr n (by simpa using congrArg re hn)

private theorem add_piece (z : ℂ) :
    piece ν ε x 1 1 z = piece ν ε x 1 (-1) z + piece ν ε x 0 2 z := by
  unfold piece combination
  ring

private theorem real_split (hν : 0 < ν) :
    𝓕 (window ν ε) x =
      HIntegral (piece ν ε x 1 (-1)) (-1) (1/2) 0 +
      HIntegral (piece ν ε x 1 1) (1/2) 1 0 +
      HIntegral (piece ν ε x 0 2) 0 (1/2) 0 := by
  have hw : 𝓕 (window ν ε) x = ∫ t in (-1 : ℝ)..1, window ν ε t * wave x t := by
    rw [Real.fourier_real_eq_integral_exp_smul,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun t : ℝ ↦ window ν ε t * wave x t)
      (s := Icc (-1) 1) fun t ht ↦ by rw [window, ite_eq_right ht, zero_mul]]
    exact integral_congr_ae (.of_forall fun t ↦ by simp only [wave, smul_eq_mul]; push_cast; ring_nf)
  have hwc : Continuous (fun t : ℝ ↦ window ν ε t * wave x t) :=
    (continuous_window ε hν.ne').mul (by unfold wave; fun_prop)
  have hi (u v : ℝ) (c d : ℂ) := (piece.continuous_real ν ε x c d hν.ne').intervalIntegrable u v
    (μ := volume)
  simp only [hw, HIntegral, ofReal_zero, zero_mul, add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hwc.intervalIntegrable _ 0)
    (hwc.intervalIntegrable 0 _)]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ piece ν ε x 1 (-1) t)
      (fun t ht ↦ by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht;
                     rw [window_left ε ν ht]; rfl),
    intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun t : ℝ ↦ piece ν ε x 1 1 t)
      (fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; rw [window_right ε ν ht]; rfl)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0 1 (-1)) (hi 0 (1/2) 1 (-1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2) 1 1) (hi (1/2) 1 1 1),
      intervalIntegral.integral_congr (a := 0) (b := 1/2) (f := fun t : ℝ ↦ piece ν ε x 1 1 t)
        (fun t _ ↦ add_piece ν ε x t),
      intervalIntegral.integral_add (hi 0 (1/2) 1 (-1)) (hi 0 (1/2) 0 2)]
  abel

private theorem int_range {n : ℤ} (hl : -1 ≤ (n : ℝ)) (hr : (n : ℝ) ≤ 1 / 2) :
    n = -1 ∨ n = 0 := by
  have h₁ : -1 ≤ n := by exact_mod_cast hl
  have h₂ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

private theorem shift_left (hν : 0 < ν) {y : ℝ} (hy : 0 ≤ y ∨ y < -ν / (2 * π)) :
    HIntegral (piece ν ε x 1 (-1)) (-1) (1/2) 0 =
      HIntegral (piece ν ε x 1 (-1)) (-1) (1/2) y +
      VIntegral (piece ν ε x 1 (-1)) (-1) 0 y - VIntegral (piece ν ε x 1 (-1)) (1/2) 0 y +
      (if 0 ≤ y then 0 else ↑(Real.exp (-ν * x))) := by
  have hp : -ν / (2 * π) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hreg (z : ℂ) (hz : z.re ∈ Icc (-1) (1/2)) (hn : z ≠ pole ν 0) :
      0 ≤ meromorphicOrderAt (piece ν ε x 1 (-1)) z := by
    rw [← not_lt, piece.poles]
    rintro ⟨n, rfl, hn'⟩
    rw [pole_re] at hz
    rcases int_range hz.1 hz.2 with rfl | rfl
    · simp at hn'
    · exact hn rfl
  rcases hy with hy | hy
  · rw [ite_eq_left hy, add_zero]
    refine HIntegral_shift_regular (by norm_num) (fun z _ _ ↦ piece.meromorphic _ _ _ _ _ z)
      fun z hz hi ↦ hreg z hz ?_
    rintro rfl
    rw [pole_im, uIcc_of_le hy] at hi
    exact hp.not_ge hi.1
  · have hn := (hy.trans hp).not_ge
    rw [ite_eq_right hn, HIntegral_shift (by norm_num) (fun z _ _ ↦ piece.meromorphic _ _ _ _ _ z)
      {pole ν 0} ?_ ?_, ite_eq_right hn, Finset.sum_singleton, piece.residue, wave_pole]
    · simp only [Int.cast_zero, zero_mul, sub_zero, one_mul]
      field_simp
      ring_nf
      simp
    · simp only [Finset.mem_singleton, forall_eq, pole_re, pole_im, uIoo_of_ge (hy.trans hp).le]
      exact ⟨by norm_num, hy, hp⟩
    · simpa only [Finset.mem_singleton] using
        fun z hz (_ : z.im ∈ uIcc 0 y) ↦ hreg z hz

private theorem shift_right (y : ℝ) :
    HIntegral (piece ν ε x 1 1) (1/2) 1 0 =
      HIntegral (piece ν ε x 1 1) (1/2) 1 y +
      VIntegral (piece ν ε x 1 1) (1/2) 0 y - VIntegral (piece ν ε x 1 1) 1 0 y := by
  refine HIntegral_shift_regular (by norm_num) (fun z _ _ ↦ piece.meromorphic _ _ _ _ _ z) ?_
  intro z hz _
  rw [← not_lt, piece.poles]
  rintro ⟨n, rfl, hn⟩
  rw [pole_re] at hz
  have h₁ : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [hz.1])
  have h₂ : n ≤ 1 := by exact_mod_cast hz.2
  have : n = 1 := by omega
  simp [this] at hn

private theorem shift_center (y : ℝ) :
    HIntegral (piece ν ε x 0 2) 0 (1/2) 0 =
      HIntegral (piece ν ε x 0 2) 0 (1/2) y +
      VIntegral (piece ν ε x 0 2) 0 0 y - VIntegral (piece ν ε x 0 2) (1/2) 0 y := by
  refine HIntegral_shift_regular (by norm_num) (fun z _ _ ↦ piece.meromorphic _ _ _ _ _ z) ?_
  intro z hz _
  rw [← not_lt, piece.poles]
  rintro ⟨n, rfl, hn⟩
  rw [pole_re] at hz
  rcases int_range (show -1 ≤ (n : ℝ) by linarith [hz.1]) hz.2 with rfl | rfl
  · norm_num at hz
  · simp at hn

private theorem vertical_center (y : ℝ) :
    VIntegral (piece ν ε x 1 1) (1/2) 0 y = VIntegral (piece ν ε x 1 (-1)) (1/2) 0 y +
      VIntegral (piece ν ε x 0 2) (1/2) 0 y := by
  have h (n : ℤ) : (1 / 2 : ℝ) ≠ n := by
    intro he
    rcases int_range (show -1 ≤ (n : ℝ) by linarith) (le_of_eq he.symm) with rfl | rfl <;>
      norm_num at he
  simp only [VIntegral, add_piece, intervalIntegral.integral_add
    (piece.intervalIntegrable_vertical ν ε x 1 (-1) h y)
    (piece.intervalIntegrable_vertical ν ε x 0 2 h y), smul_add]

private theorem vertical_right_left {s : ℝ} (hs : s = -1 ∨ s = 1) (y : ℝ) :
    VIntegral (piece ν ε x 1 s) s 0 y =
      s * wave x s * VIntegral (piece ν ε x 0 1) 0 0 y := by
  simp only [VIntegral, smul_eq_mul, ofReal_zero, zero_add]
  rw [mul_left_comm (↑s * wave x s) I]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (-ν / (2 * π)))] with t ht
  have hn (z : ℂ) (hz : z.im = t) : -2 * π * I * z + ν ≠ 0 := by
    intro he
    have hh := congrArg re he
    rw [w_re, hz, zero_re] at hh
    exact ht ((eq_div_iff (by positivity : 2 * π ≠ 0)).mpr (by linarith))
  have hc : combination ν ε 1 s (s + t * I) = s * Phi_star ν ε (t * I) := by
    rcases hs with rfl | rfl
    · rw [ofReal_neg, ofReal_one, add_comm, ← sub_eq_add_neg, neg_one_mul]
      exact combination.sub_one ε ν _ (hn _ (by simp)) (hn _ (by simp))
    · rw [ofReal_one, add_comm, one_mul]
      exact combination.add_one ε ν _ (hn _ (by simp)) (hn _ (by simp))
  rw [piece, hc, wave_add, piece, combination]
  ring

private theorem vertical_double (y : ℝ) :
    VIntegral (piece ν ε x 0 2) 0 0 y = 2 * VIntegral (piece ν ε x 0 1) 0 0 y := by
  simp only [VIntegral, smul_eq_mul]
  rw [mul_left_comm (2 : ℂ) I]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by unfold piece combination; ring

/-- The correction in real coordinates. -/
def increment (ν ε x t : ℝ) : ℂ :=
  (B ε (ν + t) - B ε ν) * ↑(Real.exp (x * t))

private theorem vertical_scaled (y : ℝ) :
    VIntegral (piece ν ε x 0 1) 0 0 y =
      (1 / (2 * π : ℂ) ^ 2) * ∫ t in (0 : ℝ)..2 * π * y, increment ν ε x t := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := y) (f := increment ν ε x) (2 * π)
  rw [mul_zero, Complex.real_smul] at h
  rw [VIntegral, smul_eq_mul, ← h, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [ofReal_zero, zero_add, piece, combination, zero_mul, one_mul, Phi_star, wave_axis,
    increment]
  rw [show x * (2 * π * t) = 2 * π * x * t by ring]
  push_cast
  rw [show -2 * π * I * (t * I) + ν = ν + 2 * π * t by ring_nf; simp]
  field_simp

/-- The three translated horizontal pieces. -/
def remainder (ν ε x y : ℝ) : ℂ :=
  HIntegral (piece ν ε x 1 (-1)) (-1) (1/2) y + HIntegral (piece ν ε x 1 1) (1/2) 1 y +
    HIntegral (piece ν ε x 0 2) 0 (1/2) y

/-- A finite-height formula. Crossing the pole row contributes the exponential. -/
theorem fourier_shift (hν : 0 < ν) {y : ℝ} (hy : 0 ≤ y ∨ y < -ν / (2 * π)) :
    𝓕 (window ν ε) x = remainder ν ε x y +
      ((Real.sin (π * x) : ℂ) ^ 2 / (π : ℂ) ^ 2) *
        (∫ t in (0 : ℝ)..2 * π * y, increment ν ε x t) +
      (if 0 ≤ y then 0 else ↑(Real.exp (-ν * x))) := by
  have hl := vertical_right_left ν ε x (s := -1) (.inl rfl) y
  have hr := vertical_right_left ν ε x (s := 1) (.inr rfl) y
  simp only [ofReal_neg, ofReal_one, neg_one_mul, one_mul] at hl hr
  rw [real_split ν ε x hν, shift_left ν ε x hν hy, shift_right ν ε x y, shift_center ν ε x y,
    vertical_center, hl, hr, vertical_double, vertical_scaled, remainder]
  linear_combination
    (1 / (2 * (π : ℂ)) ^ 2 * (∫ t in (0 : ℝ)..2 * π * y, increment ν ε x t)) * wave_difference x

end ExponentialKernel
