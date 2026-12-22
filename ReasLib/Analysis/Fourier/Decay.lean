/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Integrability from power decay of the Fourier transform

A pointwise bound away from zero combines with the L¹ estimate at low
frequencies. The resulting integrable envelope also applies to rescaled
frequencies.
-/

public section

open MeasureTheory Filter Asymptotics FourierTransform Real

namespace Real

theorem fourier_sub_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (u : ℝ) :
    𝓕 (fun x ↦ f x - g x) u = 𝓕 f u - 𝓕 g u := by
  simp only [fourier_eq, smul_sub]
  exact integral_sub ((fourierIntegral_convergent_iff u).2 hf)
    ((fourierIntegral_convergent_iff u).2 hg)

theorem fourier_const_mul_apply {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x ↦ c * f x) u = c * 𝓕 f u :=
  congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E} {C : ℝ}

theorem norm_fourier_le_one_add_sq
    (h : ∀ u : ℝ, u ≠ 0 → ‖𝓕 f u‖ ≤ C / u ^ 2) (u : ℝ) :
    ‖𝓕 f u‖ ≤ ((∫ t, ‖f t‖) + C) / (1 + ‖u‖ ^ 2) := by
  have hu : ‖𝓕 f u‖ * ‖u‖ ^ 2 ≤ C := by
    by_cases hu : u = 0
    · simpa [hu] using (norm_nonneg _).trans (h 1 one_ne_zero)
    · simpa only [Real.norm_eq_abs, sq_abs] using (le_div_iff₀ (sq_pos_of_ne_zero hu)).mp (h u hu)
  rw [le_div_iff₀ (by positivity), mul_add, mul_one]
  exact add_le_add (norm_fourier_le_integral_norm _ _) hu

theorem isBigO_fourier_of_div_sq (h : ∀ u : ℝ, u ≠ 0 → ‖𝓕 f u‖ ≤ C / u ^ 2) :
    𝓕 f =O[cofinite] fun u : ℝ ↦ 1 / u ^ 2 := by
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_cofinite_ne (0 : ℝ)] with u hu
  simpa [div_eq_mul_inv] using h u hu

theorem continuous_fourier_of_integrable (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hf

protected theorem Internal.rpow_neg_integrableAtFilter_atTop {β : ℝ} (hβ : 1 < β) :
    IntegrableAtFilter (fun y : ℝ ↦ |y| ^ (-β)) Filter.atTop volume := by
  refine ⟨Set.Ioi 1, Filter.Ioi_mem_atTop 1, ?_⟩
  rw [integrableOn_congr_fun (fun y hy ↦ ?_) measurableSet_Ioi]
  · rw [integrableOn_Ioi_rpow_iff zero_lt_one]; exact neg_lt_neg_iff.mpr hβ
  · exact congrArg (· ^ (-β)) (abs_of_pos (zero_lt_one.trans_le (Set.mem_Ioi.mp hy).le))

/-- A pointwise Fourier bound with any exponent greater than one suffices. -/
theorem integrable_fourier_of_div_rpow {β : ℝ} (hβ : 1 < β)
    (hf : Integrable f) (h : ∀ y : ℝ, y ≠ 0 → ‖𝓕 f y‖ ≤ C / |y| ^ β) :
    Integrable (𝓕 f) := by
  have h_cont := continuous_fourier_of_integrable hf
  have h_loc : LocallyIntegrable (𝓕 f) := h_cont.locallyIntegrable
  have h_int_top := Internal.rpow_neg_integrableAtFilter_atTop hβ
  have h_int_bot : IntegrableAtFilter (fun y : ℝ ↦ |y| ^ (-β)) Filter.atBot volume := by
    rw [← Filter.map_neg_atTop, measurableEmbedding_neg.integrableAtFilter_iff_comap]
    have : (volume : Measure ℝ).comap Neg.neg = volume := by
      convert! (MeasurableEquiv.neg ℝ).map_symm.symm using 1; simp
    rw [this, Function.comp_def]; simp only [abs_neg]; exact h_int_top
  have h_bound : ∀ y ≠ 0, ‖𝓕 f y‖ ≤ C * ‖|y| ^ (-β)‖ := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), rpow_neg (abs_nonneg y), ← div_eq_mul_inv]
    exact h y hy
  apply h_loc.integrable_of_isBigO_atBot_atTop (g := fun y ↦ |y| ^ (-β)) (g' := fun y ↦ |y| ^ (-β))
  · apply IsBigO.of_bound C; filter_upwards [Filter.eventually_ne_atBot 0] with y hy using h_bound y hy
  · exact h_int_bot
  · apply IsBigO.of_bound C; filter_upwards [Filter.eventually_ne_atTop 0] with y hy using h_bound y hy
  · exact h_int_top

theorem integrable_fourier_of_div_sq (hf : Integrable f)
    (h : ∀ u : ℝ, u ≠ 0 → ‖𝓕 f u‖ ≤ C / u ^ 2) :
    Integrable (𝓕 f) := by
  refine integrable_fourier_of_div_rpow (C := C) (β := 2) (by norm_num) hf (fun u hu ↦ ?_)
  simpa using h u hu

end Real
