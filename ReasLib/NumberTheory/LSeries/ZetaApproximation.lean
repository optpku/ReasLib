/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.ZetaOscillation
public import ReasLib.NumberTheory.LSeries.ZetaAbelContinuation
import ReasLib.Analysis.Analytic.Parity
import ReasLib.Analysis.Convex.ShiftedSum
import ReasLib.Analysis.Complex.Cotangent
import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.Harmonic.Bounds
import ReasLib.NumberTheory.LSeries.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An explicit approximation to zeta at a half-integer cutoff

Poisson summation of a truncated power gives a main term from the
endpoint correction and an absolutely summable remainder. Pairing
neighbouring translates controls the cubic error. The centered Abel
identity at the far endpoint then allows that endpoint to tend to infinity.
-/

@[expose] public section
noncomputable section
open Real Complex Filter MeasureTheory FourierTransform
open scoped FourierTransform Topology

theorem FourierTransform.tendsto_fourier_sum_cpow {a b : ℝ} (ha : ¬∃ n : ℤ, a = n)
    (hb : ¬∃ n : ℤ, b = n) (hab : a ≤ b) (ha' : 0 < a) {s : ℂ} (hs1 : s ≠ 1) :
    let f := (Set.Icc a b).indicator (fun y : ℝ ↦ (y : ℂ) ^ (-s))
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (FourierTransform.fourier f (n + 1) + FourierTransform.fourier f (-(n + 1))))
      atTop (𝓝 ((∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s)) -
        ((b ^ (1 - s) : ℂ) - (a ^ (1 - s) : ℂ)) / (1 - s))) := by
  have hi := integral_cpow (a := a) (b := b) (r := -s) (Or.inr
    ⟨fun h ↦ hs1 (neg_inj.mp h), by simp [Set.uIcc_of_le hab, ha'.not_ge]⟩)
  rw [show -s + 1 = 1 - s by ring] at hi
  have h := FourierTransform.tendsto_fourier_indicator_sum_nat ha'.le hab
    (not_exists.mp ha) (not_exists.mp hb)
    (continuousOn_ofReal_cpow_of_zero_notMem (r := -s) (by simp [ha'.not_ge]))
    fun x hx ↦ (hasDerivAt_ofReal_cpow (ha'.trans hx.1).ne' _).differentiableAt
  simpa only [hi, Complex.ofReal_natCast] using h

namespace riemannZeta

/-- Correction for the last half-cell in the partial sum. -/
def halfIntegerCorrection (θ : ℝ) : ℂ :=
  I / 2 * ((Complex.sin (π * θ) : ℂ)⁻¹ - (π * θ : ℂ)⁻¹)

/-- Coefficient of the explicit remainder, with the removable value at zero. -/
def halfIntegerError (σ θ : ℝ) : ℝ :=
  if θ ≠ 0 then
    σ / 2 * ((1 / (Complex.sin (π * θ) ^ 2 : ℂ)).re - (1 / ((π * θ) ^ 2 : ℂ)).re) +
      |θ| / (2 * π ^ 2) * (1 / (1 - |θ|) ^ 3 + 2 * (riemannZeta 3).re - 1)
  else σ / 6

/-- Partial sum with the integral and the oscillatory boundary term removed. -/
def halfIntegerApprox (a : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) -
    (a ^ (1 - s) : ℂ) / (1 - s) -
    halfIntegerCorrection (s.im / (2 * π * a)) * (a : ℂ) ^ (-s)

private lemma mem_integerComplement_of_abs_lt_one {ϑ : ℝ} (hϑ_lt : |ϑ| < 1) (hϑ : ϑ ≠ 0) :
    (ϑ : ℂ) ∈ integerComplement := by
  simp only [integerComplement, Set.mem_compl_iff, Set.mem_range, not_exists]
  intro n hn
  have hϑ_eq : ϑ = (n : ℝ) := by exact_mod_cast hn.symm
  have : |n| < 1 := by exact_mod_cast (hϑ_eq ▸ hϑ_lt : |(n : ℝ)| < 1)
  exact hϑ <| hϑ_eq.trans <| by rw [abs_lt] at this; exact_mod_cast (show n = 0 by omega)

private theorem hasSum_paired_square {θ : ℝ} (hθ : |θ| < 1) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 - θ)^2 + 1 / (n + 1 + θ)^2)
      (if θ = 0 then π^2 / 3 else π^2 / Real.sin (π * θ)^2 - 1 / θ^2) := by
  by_cases h : θ = 0
  · have hζ := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [h, one_div, show π ^ 2 / 6 + π ^ 2 / 6 = π ^ 2 / 3 by ring]
      using hζ.add hζ
  rw [ite_eq_right h, ← Complex.hasSum_ofReal]
  push_cast
  exact hasSum_pi_sq_div_sin_sq_sub_inv_sq (mem_integerComplement_of_abs_lt_one hθ h)

theorem hasSum_cpowBoundary {s : ℂ} {t : ℝ} (h : |s.im / (2 * π * t)| < 1) :
    HasSum (fun n ↦ cpowBoundary s n t)
      (-(halfIntegerCorrection (s.im / (2 * π * t)) * (t : ℂ) ^ (-s))) := by
  let θ := s.im / (2 * π * t)
  have hθ : (θ : ℂ) = 0 ∨ (θ : ℂ) ∈ integerComplement :=
    (eq_or_ne θ 0).imp (fun e ↦ by rw [e, ofReal_zero]) (mem_integerComplement_of_abs_lt_one h)
  convert (hasSum_cosecant_sub_inv hθ).mul_left ((t : ℂ) ^ (-s) / (2 * π * I)) using 1
  · rfl
  change -(halfIntegerCorrection θ * _) = _
  rw [div_mul_eq_div_div, Complex.div_I]
  unfold halfIntegerCorrection
  field_simp

/-- Total contribution of the paired nonzero frequencies. -/
theorem hasSum_fourier_cpow_halfInteger {s : ℂ} (hσ : 0 ≤ s.re) {a b : ℝ} (hab : a ≤ b)
    (ha' : Int.fract a = 1 / 2) (hb' : Int.fract b = 1 / 2) (haτ : |s.im| / (2 * π) < a) :
    let θ := s.im / (2 * π * a)
    let f := (Set.Icc a b).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s))
    ∃ E : ℂ, HasSum (fun n : ℕ ↦ 𝓕 f (n + 1) + 𝓕 f (-(n + 1)))
      (-(halfIntegerCorrection θ * (a : ℂ) ^ (-s)) -
        -(halfIntegerCorrection (s.im / (2 * π * b)) * (b : ℂ) ^ (-s)) + E) ∧
      ‖E‖ ≤ halfIntegerError s.re θ / a ^ (s.re + 1) := by
  intro θ f
  have ha := lt_of_le_of_lt (by positivity) haτ
  have hlt (t : ℝ) (ht : a ≤ t) : |s.im / (2 * π * t)| < 1 := by
    have ht₀ := ha.trans_le ht
    rw [← div_div, abs_div, abs_div, abs_of_pos two_pi_pos, abs_of_pos ht₀, div_lt_one ht₀]
    exact haτ.trans_le ht
  have hθ : |θ| < 1 := hlt a le_rfl
  let E (n : ℕ) := 𝓕 f (n + 1) + 𝓕 f (-(n + 1)) - (cpowBoundary s n a - cpowBoundary s n b)
  obtain ⟨hc, hcubic⟩ := Real.summable_shift_pair_pow (k := 3) (by decide) hθ
  have hζ := congrArg Complex.re (natCast_eq_ofReal_tsum (by decide : 1 < 3))
  rw [Complex.ofReal_re, Nat.cast_ofNat] at hζ
  rw [← hζ] at hcubic
  have hsum := (((hasSum_paired_square hθ).mul_left s.re).add
    (hc.hasSum.mul_left |θ|)).mul_left (a ^ (-(s.re + 1)) / (2 * π ^ 2))
  have hb := norm_fourier_indicator_cpow_pair_sub_le hab ha' hb' hσ haτ
  have he : Summable E := Summable.of_norm_bounded hsum.summable hb
  refine ⟨∑' n, E n, ?_, ?_⟩
  · have hmain := (hasSum_cpowBoundary hθ).sub (hasSum_cpowBoundary (hlt b hab))
    exact (hmain.add he.hasSum).congr_fun fun n ↦ by simp only [E, f, add_sub_cancel]
  refine (norm_tsum_le_tsum_norm he.norm).trans
    ((he.norm.tsum_le_tsum hb hsum.summable).trans ?_)
  rw [hsum.tsum_eq, Real.rpow_neg ha.le]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hcubic (abs_nonneg θ))) (by positivity)).trans_eq ?_
  have hre (t : ℝ) : (1 / (t : ℂ)^2).re = 1 / t^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, ofReal_re]
  unfold halfIntegerError
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, hre, hre]
  rcases eq_or_ne θ 0 with h | h
  · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), h, abs_zero]
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_left h]
    field_simp

private theorem tendsto_halfIntegerCorrection {s : ℂ} (hσ : 0 < s.re) :
    Tendsto (fun b : ℝ ↦ halfIntegerCorrection (s.im / (2 * π * b)) * (b : ℂ) ^ (-s))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun b : ℝ ↦ (b : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_neg_atTop hσ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    simp [norm_cpow_eq_rpow_re_of_pos hb]
  have ht : Tendsto (fun b : ℝ ↦ s.im / (2 * π * b)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π)) s.im
  have ht' : Tendsto (fun b : ℝ ↦ (π : ℂ) * ↑(s.im / (2 * π * b))) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul (π : ℂ)
  simpa [halfIntegerCorrection, Function.comp_def] using
    (((analyticAt_inv_sin_sub_inv.continuousAt.tendsto.comp ht').const_mul (I / 2)).mul hp)


/-- The centered Abel remainder at a half-integer. -/
theorem sum_cpow_neg_sub_le {b : ℝ} (hb : 0 < b) (hb' : Int.fract b = 1 / 2)
    {s : ℂ} (hs : s ≠ 1) (hσ : 0 < s.re) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℂ) ^ (-s)) - (riemannZeta s + (b : ℂ) ^ (1 - s) / (1 - s))‖ ≤
      ‖s‖ / (2 * s.re * b ^ s.re) := by
  rw [sum_cpow_neg_eq_centered hb hσ hs, hb']
  push_cast
  rw [sub_self, zero_mul, add_zero, add_sub_cancel_left, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_centered_integral_le hb hσ) (norm_nonneg _)).trans_eq ?_
  rw [Real.rpow_neg hb.le]
  ring

private theorem not_integer {x : ℝ} (h : Int.fract x = 1 / 2) : ¬ ∃ n : ℤ, x = n := by
  rintro ⟨n, rfl⟩
  norm_num at h

/-- Comparison of any two admissible cutoffs, including imaginary exponents. -/
theorem norm_halfIntegerApprox_sub_le {s : ℂ} (hs : s ≠ 1) (hσ : 0 ≤ s.re)
    {a b : ℝ} (hab : a ≤ b) (ha' : Int.fract a = 1 / 2) (hb' : Int.fract b = 1 / 2)
    (haτ : |s.im| / (2 * π) < a) :
    ‖halfIntegerApprox b s - halfIntegerApprox a s‖ ≤
      halfIntegerError s.re (s.im / (2 * π * a)) / a ^ (s.re + 1) := by
  have ha : 0 < a := lt_of_le_of_lt (by positivity) haτ
  obtain ⟨E, hE, he⟩ := hasSum_fourier_cpow_halfInteger hσ hab ha' hb' haτ
  have h := tendsto_nhds_unique
    (tendsto_fourier_sum_cpow (not_integer ha') (not_integer hb') hab ha hs)
    hE.tendsto_sum_nat
  have hsum := Finset.sum_Ioc_consecutive (fun n : ℕ ↦ (n : ℂ) ^ (-s)) (Nat.zero_le _)
    (Nat.floor_mono hab)
  rw [← Finset.Icc_succ_left_eq_Ioc, ← Finset.Icc_succ_left_eq_Ioc (0 : ℕ),
    show Order.succ (0 : ℕ) = 1 from rfl] at hsum
  have heq : halfIntegerApprox b s - halfIntegerApprox a s = E := by
    rw [halfIntegerApprox, halfIntegerApprox, ← hsum, eq_add_of_sub_eq h]
    ring
  rwa [heq]

/-- Convergence along every sequence of half-integers tending to infinity. -/
theorem tendsto_halfIntegerApprox {s : ℂ} (hs : s ≠ 1) (hσ : 0 < s.re)
    {ι : Type*} {l : Filter ι} {b : ι → ℝ} (hb : Tendsto b l atTop)
    (h : ∀ᶠ i in l, Int.fract (b i) = 1 / 2) :
    Tendsto (fun i ↦ halfIntegerApprox (b i) s) l (𝓝 (riemannZeta s)) := by
  have hE : Tendsto (fun i ↦ ‖s‖ / (2 * s.re * b i ^ s.re)) l (𝓝 0) :=
    ((tendsto_rpow_atTop hσ |>.comp hb).const_mul_atTop (by positivity : 0 < 2 * s.re)
      ).const_div_atTop ‖s‖
  have hc := ((tendsto_halfIntegerCorrection hσ).comp hb).norm
  rw [norm_zero] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((zero_add (0 : ℝ)) ▸ hE.add hc)
  filter_upwards [h, hb.eventually (eventually_gt_atTop 0)] with i hi hi₀
  rw [halfIntegerApprox, sub_right_comm, sub_right_comm _ _ (riemannZeta s), sub_sub _ (riemannZeta s)]
  exact (norm_sub_le ..).trans (add_le_add (sum_cpow_neg_sub_le hi₀ hi hs hσ) le_rfl)

private theorem halfInteger_bound_pos {s : ℂ} (hs : s ≠ 1) (hσ : 0 < s.re)
    {a : ℝ} (ha' : Int.fract a = 1 / 2) (haτ : |s.im| / (2 * π) < a) :
    ‖riemannZeta s - halfIntegerApprox a s‖ ≤
      halfIntegerError s.re (s.im / (2 * π * a)) / a ^ (s.re + 1) := by
  let b (n : ℕ) : ℝ := n + 1 / 2
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hf (n : ℕ) : Int.fract (b n) = 1 / 2 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, n, by simp [b]⟩
  apply le_of_tendsto ((tendsto_halfIntegerApprox hs hσ hb (Eventually.of_forall hf)).sub_const
    (halfIntegerApprox a s)).norm
  filter_upwards [hb.eventually (eventually_ge_atTop a)] with n hn
  exact norm_halfIntegerApprox_sub_le hs hσ.le hn ha' (hf n) haτ

/-- Analog of the approximation for the holomorphic part of zeta.
The divided difference evaluates to `-log a` at the removed pole. -/
def halfIntegerRegularPart (a : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) +
    dslope (fun w : ℂ ↦ (a : ℂ) ^ (1 - w)) 1 s -
    halfIntegerCorrection (s.im / (2 * π * a)) * (a : ℂ) ^ (-s)

theorem halfIntegerRegularPart_one {a : ℝ} (ha : 0 < a) :
    halfIntegerRegularPart a 1 = (harmonic ⌊a⌋₊ : ℂ) - ↑(Real.log a) := by
  rw [halfIntegerRegularPart, dslope_same,
    (((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).deriv,
    Complex.ofReal_log ha.le, harmonic_eq_sum_Icc]
  simp [halfIntegerCorrection, sub_eq_add_neg, Complex.cpow_neg]

theorem sub_halfIntegerRegularPart_eq {a : ℝ} {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₀ s - halfIntegerRegularPart a s = riemannZeta s - halfIntegerApprox a s := by
  rw [riemannZeta_eq_inv_sub_add hs, halfIntegerRegularPart, halfIntegerApprox,
    dslope_of_ne _ hs, slope_def_field, sub_self, Complex.cpow_zero,
    show 1 - s = -(s - 1) by ring, div_neg]
  ring

private theorem continuousAt_regularPart {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ContinuousAt (fun t : ℝ ↦ halfIntegerRegularPart a (s + t)) 0 := by
  have ha' := Complex.ofReal_mem_slitPlane.mpr ha
  have hd : Differentiable ℂ (fun w : ℂ ↦ (a : ℂ) ^ (1 - w)) := fun w ↦
    (((hasDerivAt_id' w).const_sub 1).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).differentiableAt
  have hc : Continuous (dslope (fun w : ℂ ↦ (a : ℂ) ^ (1 - w)) 1) :=
    continuous_iff_continuousAt.mpr fun w ↦ ((hd.analyticAt w).dslope 1).continuousAt
  simp only [halfIntegerRegularPart, add_im, ofReal_im, add_zero]
  refine ContinuousAt.sub (ContinuousAt.add ?_ ?_) ?_
  · apply tendsto_finsetSum
    intro i hi
    exact continuousAt_const.cpow (by fun_prop)
      (.inl (by have hi' := (Finset.mem_Icc.mp hi).1; norm_cast))
  · exact hc.continuousAt.comp (f := fun t : ℝ ↦ s + t) (by fun_prop)
  · exact continuousAt_const.mul (continuousAt_const.cpow (by fun_prop) ha')

/-- Uniform formulation through the pole and up to the imaginary axis. -/
theorem norm_sub_halfIntegerRegularPart_le {s : ℂ} (hσ : 0 ≤ s.re)
    {a : ℝ} (ha' : Int.fract a = 1 / 2) (haτ : |s.im| / (2 * π) < a) :
    ‖riemannZeta₀ s - halfIntegerRegularPart a s‖ ≤
      halfIntegerError s.re (s.im / (2 * π * a)) / a ^ (s.re + 1) := by
  have ha : 0 < a := lt_of_le_of_lt (by positivity) haτ
  have hc : ContinuousAt (fun t : ℝ ↦ s + t) 0 := by fun_prop
  have hz : ContinuousAt (fun t : ℝ ↦ riemannZeta₀ (s + t)) 0 :=
    differentiable_riemannZeta₀.continuous.continuousAt.comp (f := fun t : ℝ ↦ s + t) hc
  have hr : ContinuousAt (fun t : ℝ ↦
      halfIntegerError (s.re + t) (s.im / (2 * π * a)) / a ^ (s.re + t + 1)) 0 := by
    unfold halfIntegerError
    split_ifs <;> fun_prop (disch := positivity)
  have hi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), s + ↑t ≠ 1 := by
    by_cases hs : s = 1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [hs, (Set.mem_Ioi.mp ht).ne']
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_ne_nhds (by simpa using hs))
  have hl := (hz.sub (continuousAt_regularPart ha s)).norm
  suffices ‖riemannZeta₀ (s + ↑(0 : ℝ)) - halfIntegerRegularPart a (s + ↑(0 : ℝ))‖ ≤
      halfIntegerError (s.re + 0) (s.im / (2 * π * a)) / a ^ (s.re + 0 + 1) by simpa
  apply le_of_tendsto_of_tendsto (hl.continuousWithinAt (s := Set.Ioi 0))
    (hr.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [hi, self_mem_nhdsWithin] with t ht ht'
  have hpos : 0 < (s + t).re := by simpa using add_pos_of_nonneg_of_pos hσ (Set.mem_Ioi.mp ht')
  rw [Pi.sub_apply, sub_halfIntegerRegularPart_eq ht]
  simpa using halfInteger_bound_pos ht hpos ha' (by simpa using haτ)

/-- Explicit half-integer approximation, including the imaginary axis. -/
theorem norm_sub_halfIntegerApprox_le {s : ℂ} (hs : s ≠ 1) (hσ : 0 ≤ s.re)
    {a : ℝ} (ha' : Int.fract a = 1 / 2) (haτ : |s.im| / (2 * π) < a) :
    ‖riemannZeta s - halfIntegerApprox a s‖ ≤
      halfIntegerError s.re (s.im / (2 * π * a)) / a ^ (s.re + 1) := by
  rw [← sub_halfIntegerRegularPart_eq hs]
  exact norm_sub_halfIntegerRegularPart_le hσ ha' haτ

end riemannZeta

/-- The midpoint approximation to the Euler–Mascheroni constant, obtained
by evaluating the regular part at one. -/
theorem Real.abs_harmonic_sub_log_half_le (n : ℕ) :
    |(harmonic n : ℝ) - Real.log (n + 1 / 2) - Real.eulerMascheroniConstant| ≤
      1 / (6 * ((n : ℝ) + 1 / 2) ^ 2) := by
  let a : ℝ := n + 1 / 2
  have ha : 0 < a := by unfold a; positivity
  have hf : Int.fract a = 1 / 2 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, n, by simp [a]⟩
  have hn : ⌊a⌋₊ = n := by
    rw [show a = 1 / 2 + n by unfold a; ring, Nat.floor_add_natCast (by norm_num)]
    norm_num
  have h := riemannZeta.norm_sub_halfIntegerRegularPart_le (s := 1) (by simp) hf (by simpa)
  rw [riemannZeta.halfIntegerRegularPart_one ha, hn, riemannZeta₀_one,
    ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, ← Complex.ofReal_sub, norm_real,
    Real.norm_eq_abs, abs_sub_comm] at h
  simpa [riemannZeta.halfIntegerError, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    div_eq_mul_inv, mul_comm, a] using h
