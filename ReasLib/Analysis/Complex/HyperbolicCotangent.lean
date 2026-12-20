/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Meromorphic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import ReasLib.Analysis.Analytic.Parity

/-!
# The hyperbolic cotangent and its removable product at zero

The odd reciprocal lemma gives the regular part at the origin. Periodicity
transports it to every pole, while the norm formula for the hyperbolic
sine gives uniform bounds off the imaginary axis.
-/

@[expose] public section

open Real Filter Topology
namespace Complex

lemma sinh_zero_iff (ζ : ℂ) : sinh ζ = 0 ↔ (∃ k : ℤ, ζ = k * π * I) := by
  rw [← mul_left_inj' I_ne_zero, ← Complex.sin_mul_I, zero_mul, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; use -k; apply (mul_left_inj' I_ne_zero).mp; rw [hk]; ring_nf; simp; ring
  · rintro ⟨k, hk⟩; use -k; rw [hk]; ring_nf; simp; ring

lemma cosh_zero_iff (ζ : ℂ) : Complex.cosh ζ = 0 ↔ (∃ k : ℤ, ζ = ((k : ℂ) + 1 / 2) * π * I) := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    use -k - 1
    apply (mul_left_inj' I_ne_zero).mp
    rw [hk]
    field_simp [I_sq]
    simp; ring
  · rintro ⟨k, hk⟩
    use -k - 1
    rw [hk]
    field_simp [I_sq]
    simp; ring

lemma sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.sinh z ≠ 0 := by
  rw [ne_eq, sinh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz
  simpa using congr_arg Complex.re hk

lemma sinh_ne_zero_of_im {z : ℂ} (hz : ∀ k : ℤ, z.im ≠ (k : ℝ) * π) : Complex.sinh z ≠ 0 := by
  rw [ne_eq, sinh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz k
  simpa using congr_arg Complex.im hk

lemma cosh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.cosh z ≠ 0 := by
  rw [ne_eq, cosh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz
  simpa using congr_arg Complex.re hk

@[fun_prop]
theorem analyticAt_tanh (z : ℂ) (hz : Complex.cosh z ≠ 0) : AnalyticAt ℂ Complex.tanh z := by
  simpa [Complex.tanh_eq_sinh_div_cosh] using!
    (Complex.analyticAt_sinh.div Complex.analyticAt_cosh hz :
      AnalyticAt ℂ (fun z => Complex.sinh z / Complex.cosh z) z)

lemma cosh_ne_zero_of_sinh_zero {z : ℂ} (h : Complex.sinh z = 0) : Complex.cosh z ≠ 0 := by
  intro hc; have := Complex.cosh_sq_sub_sinh_sq z; simp [h, hc] at this

/-- If `cosh z = 0` then `sinh z ≠ 0`, since `cosh² z - sinh² z = 1`. -/
lemma sinh_ne_zero_of_cosh_zero {z : ℂ} (h : Complex.cosh z = 0) :
    Complex.sinh z ≠ 0 := by
  intro hs; have := Complex.cosh_sq_sub_sinh_sq z; simp [h, hs] at this

lemma sinh_ne_zero_of_abs_im_lt {z : ℂ} (h : |z.im| < π) (hz : z ≠ 0) : sinh z ≠ 0 := by
  rw [ne_eq, sinh_zero_iff]
  rintro ⟨k, rfl⟩
  have hk : k ≠ 0 := by rintro rfl; simp at hz
  simp only [mul_im, I_im, mul_one, I_re, mul_zero, add_zero, mul_re,
    ofReal_re, intCast_re, ofReal_im, intCast_im, sub_zero, abs_mul, abs_of_pos Real.pi_pos] at h
  exact (not_lt_of_ge (le_mul_of_one_le_left Real.pi_pos.le
    (show (1 : ℝ) ≤ |(k : ℝ)| by exact_mod_cast Int.one_le_abs hk))) h

theorem abs_re_le_norm_sinh (z : ℂ) : |z.re| ≤ ‖sinh z‖ := by
  refine (Real.self_le_sinh_iff.mpr (abs_nonneg _)).trans ?_
  rw [← Real.abs_sinh]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, norm_sinh_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Hyperbolic cotangent, extended by zero at its poles. -/
noncomputable def coth (z : ℂ) : ℂ := 1 / tanh z

theorem coth_eq (z : ℂ) : coth z = cosh z / sinh z := by
  rw [coth, tanh_eq_sinh_div_cosh, one_div, inv_div]

theorem logDeriv_sinh : logDeriv sinh = coth := by
  ext1 z
  rw [logDeriv_apply, deriv_sinh, coth_eq]

theorem tanh_add_int_mul_pi_I (z : ℂ) (m : ℤ) : tanh (z + π * I * m) = tanh z := by
  simpa [zsmul_eq_mul, mul_comm (m : ℂ)] using tanh_periodic.zsmul m z

lemma coth_add_pi_mul_I (z : ℂ) : coth (z + π * I) = coth z := by
  simp [coth]

lemma coth_conj (z : ℂ) : (starRingEnd ℂ) (coth z) = coth ((starRingEnd ℂ) z) := by
  simp [coth, Complex.tanh_conj]

@[fun_prop]
theorem meromorphicAt_coth {z : ℂ} : MeromorphicAt coth z := by fun_prop [coth]

theorem analyticAt_coth {z : ℂ} (hz : sinh z ≠ 0) : AnalyticAt ℂ coth z := by
  rw [funext coth_eq]
  exact analyticAt_cosh.div analyticAt_sinh hz

theorem analyticAt_coth_sub_inv : AnalyticAt ℂ (fun z ↦ coth z - z⁻¹) 0 := by
  have ht := analyticAt_tanh 0 (by simp)
  have hd : deriv tanh 0 = 1 := by
    rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh,
      deriv_div (by fun_prop) (by fun_prop) (by simp)]
    simp [deriv_sinh]
  simpa only [coth, one_div, hd, mul_one] using
    (show Function.Odd tanh from tanh_neg).analyticAt_inv_sub ht (by simp [hd])

/-- Analytic continuation of `z coth z` across the origin. -/
noncomputable def mulCoth (z : ℂ) : ℂ := 1 + z * (coth z - z⁻¹)

@[simp] theorem mulCoth_zero : mulCoth 0 = 1 := by simp [mulCoth]

theorem mulCoth_of_ne_zero {z : ℂ} (hz : z ≠ 0) : mulCoth z = z * coth z := by
  rw [mulCoth, mul_sub, mul_inv_cancel₀ hz, add_sub_cancel]

theorem mulCoth_even : Function.Even mulCoth := by
  intro z
  simp [mulCoth, coth, tanh_neg]
  ring

@[simp] theorem deriv_mulCoth_zero : deriv mulCoth 0 = 0 := mulCoth_even.deriv_zero

theorem deriv_mulCoth_odd : Function.Odd (deriv mulCoth) :=
  mulCoth_even.deriv_odd

theorem analyticAt_mulCoth_zero : AnalyticAt ℂ mulCoth 0 :=
  analyticAt_const.add (analyticAt_id.mul analyticAt_coth_sub_inv)

theorem analyticAt_mulCoth {z : ℂ} (h : z ≠ 0 → sinh z ≠ 0) : AnalyticAt ℂ mulCoth z := by
  by_cases hz : z = 0
  · exact hz ▸ analyticAt_mulCoth_zero
  refine (analyticAt_id.mul (analyticAt_coth (h hz))).congr ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (mulCoth_of_ne_zero hw).symm

theorem analyticAt_mulCoth_of_abs_im_lt {z : ℂ} (hz : |z.im| < π) : AnalyticAt ℂ mulCoth z :=
  analyticAt_mulCoth (sinh_ne_zero_of_abs_im_lt hz)

theorem deriv_mulCoth {z : ℂ} (hz : sinh z ≠ 0) :
    deriv mulCoth z = coth z - z / sinh z ^ 2 := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have he : mulCoth =ᶠ[𝓝 z] id * coth :=
    (eventually_ne_nhds hn).mono fun _ hw ↦ mulCoth_of_ne_zero hw
  rw [he.deriv_eq, deriv_mul differentiableAt_id (analyticAt_coth hz).differentiableAt,
    deriv_id, one_mul, id_eq]
  rw [show coth = cosh / sinh from funext coth_eq, deriv_div (by fun_prop) (by fun_prop) hz,
    deriv_cosh, deriv_sinh, ← sq, ← sq, ← neg_sub, cosh_sq_sub_sinh_sq]
  ring

theorem deriv_mulCoth_eq {z : ℂ} (hz : sinh z ≠ 0) :
    deriv mulCoth z = (sinh (2 * z) / 2 - z) / sinh z ^ 2 := by
  rw [deriv_mulCoth hz, coth_eq, sinh_two_mul]
  field_simp

theorem norm_coth_le {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : a ≤ |z.re|) :
    ‖coth z‖ ≤ 1 + 1 / a := by
  have hs := hz.trans (abs_re_le_norm_sinh z)
  have hc : ‖cosh z‖ ≤ ‖sinh z‖ + 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hi := Real.sin_sq_add_cos_sq z.im
    rw [norm_cosh_sq, add_sq, norm_sinh_sq]
    nlinarith [sq_nonneg (Real.sin z.im), norm_nonneg (sinh z)]
  rw [coth_eq, norm_div]
  calc
    _ ≤ (‖sinh z‖ + 1) / ‖sinh z‖ := by gcongr
    _ = 1 + 1 / ‖sinh z‖ := by rw [add_div, div_self (ha.trans_le hs).ne']
    _ ≤ _ := by gcongr

end Complex
