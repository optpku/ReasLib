/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.DirichletKernel
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dini inversion with a quantitative estimate

Subtract the value at the centre only inside a finite window. The remaining
amplitude is a divided difference on that window and an integrable tail
outside it. One decomposition yields convergence by Riemann–Lebesgue and a
uniform estimate by the integral triangle inequality.
-/

@[expose] public section

noncomputable section

open Real Complex Set MeasureTheory Filter
open scoped FourierTransform Topology

namespace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E} {x R : ℝ}

/-- Amplitude of the oscillatory error after subtracting the central value.
The divided difference at the centre itself is the derivative. -/
def diniAmplitude (f : ℝ → E) (x R u : ℝ) : E :=
  if u ∈ Ioc (-R) R then (-(π : ℂ)⁻¹) • dslope f x (x - u)
  else ((π : ℂ) * u)⁻¹ • f (x - u)

private theorem le_abs_of_outside {u : ℝ} (hu : u ∉ Ioc (-R) R) : R ≤ |u| := by
  exact le_of_not_gt fun h ↦ hu ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

theorem norm_diniAmplitude_le_of_outside (hR : 0 < R) {u : ℝ} (hu : u ∉ Ioc (-R) R) :
    ‖diniAmplitude f x R u‖ ≤ (π * R)⁻¹ * ‖f (x - u)‖ := by
  rw [diniAmplitude, ite_eq_right hu, norm_smul, norm_inv, norm_mul, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have := le_abs_of_outside hu
  gcongr

theorem integrable_diniAmplitude (hf : Integrable f) (hR : 0 < R)
    (hq : IntegrableOn (fun u ↦ dslope f x (x - u)) (Ioc (-R) R)) :
    Integrable (diniAmplitude f x R) := by
  rw [← integrableOn_univ, ← union_compl_self (Ioc (-R) R), integrableOn_union]
  constructor
  · exact IntegrableOn.congr_fun (hq.integrable.smul (c := -(π : ℂ)⁻¹))
      (fun _ hu ↦ by simp [diniAmplitude, hu]) measurableSet_Ioc
  · have hg : Integrable (fun u ↦ f (x - u)) := hf.comp_sub_left x
    have hb := hg.norm.const_mul ((π * R)⁻¹)
    have hm : Measurable (fun u : ℝ ↦ ((π : ℂ) * u)⁻¹) := by fun_prop
    have hi : IntegrableOn (fun u : ℝ ↦ ((π : ℂ) * u)⁻¹ • f (x - u)) (Ioc (-R) R)ᶜ := by
      refine hb.integrableOn.mono' (hm.aestronglyMeasurable.smul
        hg.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with u hu
      simpa only [diniAmplitude, ite_eq_right (show u ∉ Ioc (-R) R from hu)] using
        norm_diniAmplitude_le_of_outside (f := f) (x := x) hR (show u ∉ Ioc (-R) R from hu)
    exact hi.congr_fun (fun u hu ↦ by simp [diniAmplitude, show u ∉ Ioc (-R) R from hu])
      measurableSet_Ioc.compl

theorem integrableOn_dslope_sub (hR : 0 < R) (hc : ContinuousOn f (Icc (x - R) (x + R)))
    (hd : DifferentiableAt ℝ f x) :
    IntegrableOn (fun u ↦ dslope f x (x - u)) (Ioc (-R) R) := by
  have hmem : Icc (x - R) (x + R) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hds := (continuousOn_dslope hmem).2 ⟨hc, hd⟩
  have hmap : MapsTo (fun u : ℝ ↦ x - u) (Icc (-R) R) (Icc (x - R) (x + R)) := by
    intro u hu
    rw [mem_Icc] at hu ⊢
    constructor <;> linarith
  exact (hds.comp (by fun_prop) hmap).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem sincKernel_smul_eq (f : ℝ → E) (x T : ℝ) (hR : 0 < R) (u : ℝ) :
    sincKernel T u • f (x - u) =
      (Ioc (-R) R).indicator (fun v ↦ sincKernel T v • f x) u +
        (Real.sin (T * u) : ℂ) • diniAmplitude f x R u := by
  rw [← sincKernel_mul, mul_smul]
  unfold diniAmplitude
  split_ifs with hu
  · rw [indicator_of_mem hu, smul_smul ((π : ℂ) * u),
      show (π : ℂ) * u * -(π : ℂ)⁻¹ = ((x - u - x : ℝ) : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero]; ring,
      Complex.coe_smul, sub_smul_dslope, ← smul_add, add_sub_cancel]
  · have hn := (hR.trans_le (le_abs_of_outside hu)).ne'
    have hne : u ≠ 0 := abs_ne_zero.mp hn
    rw [indicator_of_notMem hu, zero_add,
      smul_inv_smul₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ofReal_ne_zero.mpr hne))]

theorem integrable_sin_smul {f : ℝ → E} (hf : Integrable f) (T : ℝ) :
    Integrable (fun u : ℝ ↦ (Real.sin (T * u) : ℂ) • f u) := by
  refine hf.mono ((show Continuous (fun u : ℝ ↦ (Real.sin (T * u) : ℂ)) by
    fun_prop).aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_smul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

variable [CompleteSpace E]

/-- The exact Dini decomposition at every nonnegative height. -/
theorem truncatedInv_fourier_eq_mass_add_error (hf : Integrable f) (hR : 0 < R)
    (hq : Integrable (diniAmplitude f x R)) {T : ℝ} (hT : 0 ≤ T) :
    truncatedInv (𝓕 f) x T = (∫ u in (-R)..R, sincKernel T u) • f x +
      ∫ u : ℝ, (Real.sin (T * u) : ℂ) • diniAmplitude f x R u := by
  have h : IntegrableOn (fun u ↦ sincKernel T u • f x) (Ioc (-R) R) :=
    ((continuous_sincKernel T).smul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [truncatedInv_fourier_eq_integral hf x hT]
  simp_rw [sincKernel_smul_eq f x T hR]
  rw [integral_add (h.integrable_indicator measurableSet_Ioc) (integrable_sin_smul hq T),
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_smul_const]

/-- Dini inversion under a local integrability hypothesis on a divided difference. -/
theorem tendsto_truncatedInv_fourier (hf : Integrable f) (hR : 0 < R)
    (hq : IntegrableOn (fun u ↦ dslope f x (x - u)) (Ioc (-R) R)) :
    Tendsto (fun T ↦ truncatedInv (𝓕 f) x T) atTop (𝓝 (f x)) := by
  have hi := integrable_diniAmplitude hf hR hq
  have hl := ((tendsto_integral_sincKernel hR).smul_const (f x)).add (tendsto_integral_sin_smul hi)
  rw [one_smul, add_zero] at hl
  exact hl.congr' ((eventually_ge_atTop 0).mono fun T ht ↦
    (truncatedInv_fourier_eq_mass_add_error hf hR hi ht).symm)

/-- Local inversion with the sinc kernel centred at `x`. -/
theorem tendsto_integral_sincKernel_smul (hf : Integrable f)
    {s : Set ℝ} (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s) (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun T ↦ ∫ y : ℝ, sincKernel T (x - y) • f y) atTop (𝓝 (f x)) := by
  obtain ⟨R, hR, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  rw [Real.closedBall_eq_Icc] at hr
  have hq := integrableOn_dslope_sub hR (hc.mono hr) hd
  refine (tendsto_truncatedInv_fourier hf hR hq).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T ht
  rw [truncatedInv_fourier_eq_integral hf x ht,
    ← integral_sub_left_eq_self (fun u : ℝ ↦ sincKernel T u • f (x - u)) volume x]
  simp only [sub_sub_cancel]

/-- At points away from the boundary, truncation to a measurable set only
requires regularity on that set. -/
theorem tendsto_setIntegral_sincKernel_smul {s : Set ℝ} (hs : MeasurableSet s)
    (hx : s ∈ 𝓝 x ∨ sᶜ ∈ 𝓝 x) (hf : IntegrableOn f s) (hc : ContinuousOn f s)
    (hd : x ∈ s → DifferentiableAt ℝ f x) :
    Tendsto (fun T ↦ ∫ y in s, sincKernel T (x - y) • f y) atTop (𝓝 (s.indicator f x)) := by
  have hi := hf.integrable_indicator hs
  have hl : Tendsto (fun T ↦ ∫ y : ℝ, sincKernel T (x - y) • s.indicator f y)
      atTop (𝓝 (s.indicator f x)) := by
    rcases hx with h | h
    · have he : EqOn (s.indicator f) f s := fun _ hy ↦ indicator_of_mem hy f
      exact tendsto_integral_sincKernel_smul hi h (hc.congr he)
        ((hd (mem_of_mem_nhds h)).congr_of_eventuallyEq (he.eventuallyEq_of_mem h))
    · have he : EqOn (s.indicator f) (fun _ ↦ 0) sᶜ :=
        fun _ hy ↦ indicator_of_notMem hy f
      exact tendsto_integral_sincKernel_smul hi h (continuousOn_const.congr he)
        (differentiableAt_const (0 : E) |>.congr_of_eventuallyEq (he.eventuallyEq_of_mem h))
  refine hl.congr fun T ↦ ?_
  rw [← integral_indicator hs]
  simp only [Set.indicator_smul]

/-- The derivative is only needed on a window around each evaluation point.
The threshold for the cutoff depends on the radius alone. -/
theorem eventually_norm_truncatedInv_fourier_le (hf : Integrable f) (hd : Differentiable ℝ f)
    (hR : 0 < R) :
    ∀ᶠ T in atTop, ∀ x B D : ℝ, ‖f x‖ ≤ B →
      (∀ y ∈ Icc (x - R) (x + R), ‖deriv f y‖ ≤ D) →
      ‖truncatedInv (𝓕 f) x T‖ ≤ 2 * B + D / π * (2 * R) +
        (π * R)⁻¹ * ∫ y : ℝ, ‖f y‖ := by
  have hm := (tendsto_integral_sincKernel hR).norm.eventually
    (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < (2 : ℝ)))
  filter_upwards [hm, eventually_ge_atTop 0] with T hM hT x B D hB hD
  have hx : x ∈ Icc (x - R) (x + R) := by constructor <;> linarith
  have hD₀ := (norm_nonneg _).trans (hD x hx)
  have hq := integrableOn_dslope_sub (x := x) hR hd.continuous.continuousOn (hd x)
  have ha := integrable_diniAmplitude hf hR hq
  have hlocal (u : ℝ) (hu : u ∈ Ioc (-R) R) : ‖diniAmplitude f x R u‖ ≤ D / π := by
    have hy : x - u ∈ Icc (x - R) (x + R) := by
      rw [mem_Ioc] at hu
      constructor <;> linarith
    have hs : ‖dslope f x (x - u)‖ ≤ D := by
      by_cases he : x - u = x
      · rw [he, dslope_same]; exact hD x hx
      have he' := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hmv := (convex_Icc (x - R) (x + R)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hd y) hD hx hy
      rw [dslope_of_ne _ he, slope_def_module, norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ he', mul_comm]
      exact hmv
    rw [diniAmplitude, ite_eq_left hu, norm_smul, norm_neg, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hbound : ‖∫ u : ℝ, (Real.sin (T * u) : ℂ) • diniAmplitude f x R u‖ ≤
      D / π * (2 * R) + (π * R)⁻¹ * ∫ y : ℝ, ‖f y‖ := by
    have hi : Integrable ((Ioc (-R) R).indicator (fun _ ↦ D / π)) :=
      ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
    have hg : Integrable (fun u ↦ f (x - u)) := hf.comp_sub_left x
    have hj := hg.norm.const_mul ((π * R)⁻¹)
    refine (norm_integral_le_of_norm_le (hi.add hj) ?_).trans (le_of_eq ?_)
    · filter_upwards with u
      rw [norm_smul, norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      by_cases hu : u ∈ Ioc (-R) R
      · rw [Pi.add_apply, indicator_of_mem hu]
        exact (hlocal u hu).trans (le_add_of_nonneg_right (by positivity))
      rw [Pi.add_apply, indicator_of_notMem hu, zero_add]
      exact norm_diniAmplitude_le_of_outside hR hu
    · simp only [Pi.add_apply]
      rw [integral_add hi hj, integral_indicator measurableSet_Ioc, setIntegral_const,
        smul_eq_mul, integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖f y‖) volume x,
        Real.volume_real_Ioc_of_le (by linarith : -R ≤ R)]
      ring
  rw [truncatedInv_fourier_eq_mass_add_error hf hR ha hT, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ hbound)
  rw [norm_smul]
  exact mul_le_mul hM.le hB (norm_nonneg _) (by norm_num)

end FourierTransform
