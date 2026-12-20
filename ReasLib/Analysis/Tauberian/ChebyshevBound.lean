/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Tauberian.Boundary
import ReasLib.Analysis.Fourier.BoxWindow
import ReasLib.Analysis.Fourier.Dilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Linear growth from a boundary pole

The Fourier transform of the triangular window is nonnegative everywhere
and at least one on logarithmic frequencies coming from the last half of
a sum. We pass finite subsums through the boundary limit, then sum the
dyadic bounds by induction.
-/

public section

open Real MeasureTheory Filter Set FourierTransform LSeries
open Complex hiding log
open scoped Topology

namespace LSeries
variable {A x : ℝ} {G : ℂ → ℂ} {f : ℕ → ℝ}

variable {ψ : ℝ → ℂ}

/-- For a nonnegative Fourier kernel, finite partial sums at the boundary are
controlled by the full transform of the boundary data. -/
theorem exists_bound_sum_mul_fourier_of_nonneg
    (hpos : 0 ≤ f)
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (f n : ℂ)) σ)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ tsupport ψ})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})
    (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hF : Integrable (𝓕 ψ))
    (hw : ∀ u, 0 ≤ (𝓕 ψ u).re ∧ (𝓕 ψ u).im = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → ∀ S : Finset ℕ,
      ∑ n ∈ S, f n / n * (𝓕 ψ (1 / (2 * π) * log (n / x))).re ≤ B := by
  refine ⟨(∫ t : ℝ, ‖G (1 + t * I) * ψ t‖) +
    ‖(A : ℂ)‖ * (∫ u, ‖𝓕 ψ (u / (2 * π))‖), by positivity, ?_⟩
  intro x hx S
  let w (n : ℕ) := (𝓕 ψ (1 / (2 * π) * log (n / x))).re
  let b (σ : ℝ) (n : ℕ) := if n = 0 then 0 else f n / (n : ℝ) ^ σ * w n
  have hb (σ : ℝ) (n : ℕ) : 0 ≤ b σ n := by
    have : 0 ≤ f n := hpos n
    have hw0 : 0 ≤ w n := (hw _).1
    unfold b
    split <;> positivity
  have heq (σ : ℝ) (n : ℕ) :
      term (fun i ↦ (f i : ℂ)) σ n * 𝓕 ψ (1 / (2 * π) * log (n / x)) =
        (b σ n : ℂ) := by
    have he : 𝓕 ψ (1 / (2 * π) * log (n / x)) = (w n : ℂ) :=
      Complex.ext rfl (hw _).2
    rw [he]
    by_cases hn : n = 0
    · simp [hn, b]
    · simp [b, hn, term, ofReal_cpow (Nat.cast_nonneg n)]
  have hs (σ : ℝ) (hσ : 1 < σ) : Summable (b σ) := by
    refine ((hf σ hσ).norm.mul_right (∫ t, ‖ψ t‖)).of_norm_bounded fun n ↦ ?_
    rw [← Complex.norm_real, ← heq, norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
  have ht := tendsto_tsum_mul_fourier_of_pole hf hG hG'
    hψ hK hF hx
  simp_rw [heq, ← Complex.ofReal_tsum] at ht
  have ht' := (continuous_re.tendsto _).comp ht
  simp only [Function.comp_def, ofReal_re] at ht'
  have hc : Continuous fun σ ↦ ∑ n ∈ S, b σ n := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    by_cases hn : n = 0
    · simp [hn, b]; exact continuous_const
    · have hp : (0 : ℝ) < n := by positivity
      simp only [b, ite_eq_right hn]
      fun_prop (disch := first | positivity | intro σ; positivity)
  have hle := le_of_tendsto_of_tendsto
    ((hc.tendsto 1).mono_left nhdsWithin_le_nhds) ht' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hs σ hσ).sum_le_tsum S (fun i _ ↦ hb σ i))
  have h1 (n : ℕ) : b 1 n = f n / n * (𝓕 ψ (1 / (2 * π) * log (n / x))).re := by
    by_cases hn : n = 0 <;> simp [hn, b, w]
  simp_rw [h1] at hle
  refine hle.trans ((re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · apply (norm_integral_le_integral_norm _).trans_eq
    simp_rw [norm_mul, norm_x_cpow_it _ _ hx, mul_one]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      (hF.comp_div (by positivity)).norm (ae_of_all _ fun _ ↦ norm_nonneg _))

/-- For nonnegative coefficients and nonnegative Fourier transform, the
Fourier boundary identity includes absolute convergence at the pole. -/
theorem hasSum_mul_fourier_of_nonneg
    (hpos : 0 ≤ f)
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (f n : ℂ)) σ)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ tsupport ψ})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})
    (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hF : Integrable (𝓕 ψ))
    (hw : ∀ u, 0 ≤ (𝓕 ψ u).re ∧ (𝓕 ψ u).im = 0) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (f n : ℂ) / n * 𝓕 ψ (1 / (2 * π) * log (n / x)))
      ((∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I)) +
        A * ∫ u in Ici (-log x), 𝓕 ψ (u / (2 * π))) := by
  obtain ⟨B, _, hB⟩ := exists_bound_sum_mul_fourier_of_nonneg hpos hf hG hG' hψ hK hF hw
  let w (n : ℕ) := 𝓕 ψ (1 / (2 * π) * log (n / x))
  have hs : Summable fun n ↦ (f n : ℂ) / n * w n := by
    apply Summable.of_norm
    refine summable_of_sum_le (c := B) (fun n ↦ norm_nonneg _) fun S ↦ ?_
    refine (Finset.sum_le_sum ?_).trans (hB x hx S)
    intro n _
    have hn : w n = ((w n).re : ℂ) := Complex.ext rfl (hw _).2
    change ‖(f n : ℂ) / n * w n‖ ≤ f n / n * (w n).re
    rw [norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (hpos n)]
    conv_lhs => rw [hn, Complex.norm_real, Real.norm_of_nonneg (hw _).1]
  exact hasSum_mul_fourier_of_summable hf hG hG' hψ hK hF hx hs

private theorem log_window_bound
    (hpos : 0 ≤ f)
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (f n : ℂ)) σ)
    {T : ℝ} (hT : 0 < T) (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ Icc (-T) T})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ B ∧ ∀ x : ℝ, 0 < x → ∀ S : Finset ℕ,
      ∑ n ∈ S, f n / n * (4 * sinc (δ * log (n / x)) ^ 2) ≤ B := by
  let δ := min (T / 2) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2 * δ ≤ T := by linarith [show δ ≤ T / 2 from min_le_left _ _]
  let ψ : ℝ → ℂ := fun t ↦ triangleRamp (t / δ)
  have hk : tsupport ψ ⊆ Icc (-T) T := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    have hmem : t / δ ∈ Icc (-2 : ℝ) 2 :=
      by_contra fun h ↦ ht (triangleRamp_of_not_mem h)
    rw [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have he (u : ℝ) : 𝓕 ψ u = (δ : ℂ) * unitBoxPowerSpectrum (δ * u) := by
    rw [unitBoxPowerSpectrum_eq_fourier_triangleRamp, Real.fourier_comp_div _ hd.ne',
      abs_of_pos hd, Complex.real_smul]
  have hF : Integrable (𝓕 ψ) := by
    rw [funext he]
    simpa only [div_inv_eq_mul, mul_comm δ] using
      ((integrable_unitBoxPowerSpectrum.comp_div (inv_ne_zero hd.ne')).const_mul (δ : ℂ))
  have hw (u : ℝ) : 0 ≤ (𝓕 ψ u).re ∧ (𝓕 ψ u).im = 0 := by
    rw [he, unitBoxPowerSpectrum_apply]
    simp only [← ofReal_mul, ofReal_re, ofReal_im, and_true]
    positivity
  obtain ⟨B, hB, h⟩ := exists_bound_sum_mul_fourier_of_nonneg (ψ := ψ) hpos hf
    (hG.mono fun _ hs ↦ ⟨hs.1, hk hs.2⟩) hG'
    (integrable_triangleRamp.comp_div hd.ne')
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hk) hF hw
  refine ⟨δ, B / δ, hd, min_le_right _ _, by positivity, fun x hx S ↦ ?_⟩
  rw [le_div_iff₀ hd, Finset.sum_mul]
  refine (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)).trans (h x hx S)
  rw [he, unitBoxPowerSpectrum_apply, ← ofReal_mul, ofReal_re]
  rw [show 2 * π * (δ * (1 / (2 * π) * log (n / x))) = δ * log (n / x) by field_simp]
  ring

private theorem one_le_window {δ y : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hy : 1 / 2 ≤ y) (hy' : y ≤ 1) :
    1 ≤ 4 * sinc (δ * log y) ^ 2 := by
  have ha : |log y| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos (by linarith) hy'), ← Real.log_inv]
    have hh := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < y by linarith))
    linarith [(inv_le_comm₀ (by linarith : 0 < y) (by norm_num : (0:ℝ) < 2)).mpr
      (by simpa [one_div] using hy)]
  have ha : |δ * log y| ≤ 1 := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul hd' ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hc : 1 / 2 ≤ sinc (δ * log y) :=
    le_trans (b := Real.cos (δ * log y)) (by
      have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at h
      linarith [one_sub_sq_div_two_le_cos (x := δ * log y)])
      (cos_le_sinc (by linarith [Real.pi_gt_three]))
  nlinarith


/-- A boundary extension after subtraction of a simple pole gives a linear
bound for the partial sums of any nonnegative Dirichlet coefficients. -/
theorem exists_sum_range_le_mul_of_pole
    (hpos : 0 ≤ f)
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (f n : ℂ)) σ)
    {T : ℝ} (hT : 0 < T) (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ Icc (-T) T})
    (hG' : Set.EqOn G (fun s ↦ LSeries (fun n ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ i ∈ Finset.range n, f i ≤ C * n := by
  obtain ⟨δ, B, hd, hd', hB, h⟩ := log_window_bound hpos hf hT hG hG'
  have hf0 : 0 ≤ f 0 := hpos 0
  let C := 3 * B + f 0
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [C, hB]
    let m := (n + 1) / 2
    have hmn : m < n := by unfold m; omega
    have hratio : 3 * (m : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * m ≤ 2 * n by unfold m; omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [← Finset.sum_range_add_sum_Ico _ hmn.le]
    have hw : ∑ i ∈ Finset.Ico m n, f i ≤ B * n := by
      rw [← div_le_iff₀ hn', Finset.sum_div]
      refine (Finset.sum_le_sum ?_).trans (h n hn' (Finset.Ico m n))
      intro i hi
      obtain ⟨him, hin⟩ := Finset.mem_Ico.mp hi
      have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by unfold m at him; omega)
      have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin.le
      have hi₂ : (n : ℝ) ≤ 2 * i := by exact_mod_cast (show n ≤ 2 * i by unfold m at him; omega)
      have hiW := one_le_window (y := i / (n : ℝ)) hd hd'
        (by rw [le_div_iff₀ hn']; linarith) ((div_le_one hn').mpr hin')
      exact (div_le_div_of_nonneg_left (hpos i) hi' hin').trans
        (le_mul_of_one_le_right (div_nonneg (hpos i) hi'.le) hiW)
    refine (add_le_add (ih m hmn) hw).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hratio hC, mul_nonneg hf0 hn'.le,
      show 3 * B ≤ C by unfold C; linarith]

end LSeries
