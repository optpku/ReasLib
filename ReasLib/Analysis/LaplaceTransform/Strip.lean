/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.LaplaceTransform.Bilateral
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Complex.CauchyIntegral
import ReasLib.Analysis.Asymptotics.Compact
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Strips of convergence for the bilateral Laplace transform

The substitution x = exp(-y) identifies the strip with the Mellin strip of
the logarithmic pullback. The Mellin differentiability theorem supplies
the first moment and all local uniformity needed for analyticity.
-/

@[expose] public section
noncomputable section

open Asymptotics Set Filter MeasureTheory Complex Topology

namespace LaplaceTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E} {l u σ : ℝ} {s : ℂ}

theorem bilateral_eq_mellin (f : ℝ → E) :
    bilateral f = mellin (fun x ↦ f (-Real.log x)) := by
  funext s
  rw [bilateral_eq_fourier, mellin_eq_fourier]
  apply congrArg (fun g : ℝ → E ↦ FourierTransform.fourier g (s.im / (2 * Real.pi)))
  funext y
  rw [Real.log_exp, neg_neg]
  change weight _ _ _ = (Real.exp (-s.re * y) : ℂ) • f y
  simp [weight]

/-- Integrability is also preserved by logarithmic pullback. -/
theorem mellinConvergent_iff (f : ℝ → E) (s : ℂ) :
    MellinConvergent (fun x ↦ f (-Real.log x)) s ↔
      Integrable (fun y : ℝ ↦ Complex.exp (-s * y) • f y) := by
  have hi : Real.exp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x := by
    simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  rw [MellinConvergent, ← hi, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hd (Real.exp_injective.comp neg_injective).injOn, integrableOn_univ]
  apply iff_of_eq
  apply congrArg (fun g : ℝ → E ↦ Integrable g volume)
  funext y
  simp only [Function.comp_apply, Real.log_exp, neg_neg, abs_neg, abs_of_pos (Real.exp_pos _)]
  change (Real.exp (-y) : ℂ) • ((Real.exp (-y) : ℂ) ^ (s - 1)) • f y = _
  rw [← smul_assoc, smul_eq_mul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Independent exponential rates at the two ends of the real line. -/
structure HasStrip (f : ℝ → E) (l u : ℝ) : Prop where
  top : f =O[atTop] fun y ↦ Real.exp (l * y)
  bot : f =O[atBot] fun y ↦ Real.exp (u * y)

namespace HasStrip

omit [NormedSpace ℂ E] in
private theorem pullback (hc : Continuous f) :
    LocallyIntegrableOn (fun x ↦ f (-Real.log x)) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  exact hc.comp_continuousOn (Real.continuousOn_log.mono
    (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx)).neg

omit [NormedSpace ℂ E] in
private theorem pullback_top (h : HasStrip f l u) :
    (fun x ↦ f (-Real.log x)) =O[atTop] fun x ↦ x ^ (-u) := by
  have ht : Tendsto (fun x ↦ -Real.log x) atTop atBot :=
    tendsto_neg_atBot_iff.mpr Real.tendsto_log_atTop
  refine (h.bot.comp_tendsto ht).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [Real.rpow_def_of_pos hx, mul_comm]

omit [NormedSpace ℂ E] in
private theorem pullback_bot (h : HasStrip f l u) :
    (fun x ↦ f (-Real.log x)) =O[𝓝[>] 0] fun x ↦ x ^ (-l) := by
  have ht : Tendsto (fun x ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  refine (h.top.comp_tendsto ht).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [Real.rpow_def_of_pos (show 0 < x from hx), mul_comm]

theorem integrable (h : HasStrip f l u) (hc : Continuous f) (hs : s.re ∈ Ioo l u) :
    Integrable (fun y : ℝ ↦ Complex.exp (-s * y) • f y) :=
  (mellinConvergent_iff f s).mp
    (mellinConvergent_of_isBigO_rpow (pullback hc) h.pullback_top hs.2 h.pullback_bot hs.1)

theorem integrable_weight (h : HasStrip f l u) (hc : Continuous f) (hs : σ ∈ Ioo l u) :
    Integrable (weight σ f) := by
  unfold weight
  simpa only [neg_mul] using h.integrable hc (s := σ) hs

theorem hasDerivAt (h : HasStrip f l u) (hc : Continuous f) (hs : s.re ∈ Ioo l u) :
    HasDerivAt (bilateral f) (bilateral (fun y ↦ (-y) • f y) s) s := by
  rw [bilateral_eq_mellin, bilateral_eq_mellin]
  simp only [neg_neg]
  exact (mellin_hasDerivAt_of_isBigO_rpow
    (pullback hc) h.pullback_top hs.2 h.pullback_bot hs.1).2

theorem analyticOnNhd [CompleteSpace E] (h : HasStrip f l u) (hc : Continuous f) :
    AnalyticOnNhd ℂ (bilateral f) {s | s.re ∈ Ioo l u} :=
  DifferentiableOn.analyticOnNhd (fun _ hs ↦ (h.hasDerivAt hc hs).differentiableAt.differentiableWithinAt)
    (isOpen_Ioo.preimage continuous_re)

theorem norm_weight (f : ℝ → E) (σ y : ℝ) :
    ‖weight σ f y‖ = Real.exp (-σ * y) * ‖f y‖ := by
  simp [weight, norm_smul, Complex.norm_exp]

private theorem weight_isBigO {L : Filter ℝ} {a : ℝ}
    (h : f =O[L] fun y ↦ Real.exp (a * y)) (σ : ℝ) :
    weight σ f =O[L] fun y ↦ Real.exp ((a - σ) * y) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with y hy
  simp only [norm_weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at *
  rw [sub_mul, sub_eq_neg_add, Real.exp_add, ← neg_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le

theorem tendsto_weight (h : HasStrip f l u) (hs : σ ∈ Ioo l u) :
    Tendsto (weight σ f) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨(weight_isBigO h.bot σ).trans_tendsto (Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (sub_pos.mpr hs.2)).mpr tendsto_id)),
    (weight_isBigO h.top σ).trans_tendsto (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hs.1)).mpr tendsto_id))⟩

theorem bound (h : HasStrip f l u) (hc : Continuous f) (hs : σ ∈ Ioo l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖weight σ f y‖ ≤ B := by
  have hw : Continuous (weight σ f) := by unfold weight; fun_prop
  exact hw.exists_nonneg_bound_of_eventually_le (C := 1)
    ((h.tendsto_weight hs).norm.eventually (ge_mem_nhds (by simp)))

end HasStrip

private theorem hasDerivAt_integrand (s : ℂ) (y : ℝ) (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * t) • f t)
      (Complex.exp (-s * y) • deriv f y - s • Complex.exp (-s * y) • f y) y := by
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * t))
      (-s * Complex.exp (-s * y)) y := by
    simpa [mul_comm] using ((hasDerivAt_id y).ofReal_comp.const_mul (-s)).cexp
  simpa only [Pi.smul_def, mul_smul, neg_smul, sub_eq_add_neg] using! he.smul hf.hasDerivAt

theorem deriv_weight (σ y : ℝ) (hf : DifferentiableAt ℝ f y) :
    deriv (weight σ f) y = weight σ (deriv f) y - (σ : ℂ) • weight σ f y := by
  unfold weight
  simpa only [neg_mul] using (hasDerivAt_integrand σ y hf).deriv

namespace HasStrip

theorem deriv_bound (h : HasStrip f l u) (hd : HasStrip (deriv f) l u) (hc : ContDiff ℝ 1 f)
    (hs : σ ∈ Ioo l u) : ∃ D : ℝ, ∀ y, ‖deriv (weight σ f) y‖ ≤ D := by
  obtain ⟨B, _, hb⟩ := h.bound hc.continuous hs
  obtain ⟨C, _, hC⟩ := hd.bound (hc.continuous_deriv le_rfl) hs
  refine ⟨C + ‖(σ : ℂ)‖ * B, fun y ↦ ?_⟩
  rw [deriv_weight _ _ (hc.differentiable one_ne_zero _)]
  refine (norm_sub_le ..).trans (add_le_add (hC _) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- The boundary term vanishes by integrability of both the source and its
derivative. This form avoids splitting into frequency and real part. -/
theorem bilateral_deriv (h : HasStrip f l u) (hd : HasStrip (deriv f) l u)
    (hc : ContDiff ℝ 1 f) (hs : s.re ∈ Ioo l u) :
    bilateral (deriv f) s = s • bilateral f s := by
  have hi := h.integrable hc.continuous hs
  have hj := hd.integrable (hc.continuous_deriv le_rfl) hs
  have he := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun y ↦ hasDerivAt_integrand s y (hc.differentiable one_ne_zero y))
    (hj.sub (hi.smul s)) hi
  have hk : Integrable (fun y : ℝ ↦ s • Complex.exp (-s * y) • f y) := hi.smul s
  rw [integral_sub hj hk, integral_smul, sub_eq_zero] at he
  exact he

variable {a b : ℝ}

/-- The two endpoint weights dominate every integrand in the closed strip. -/
theorem exists_norm_bound (h : HasStrip f l u) (hc : Continuous f)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖bilateral f s‖ ≤ B := by
  let g := fun y ↦ ‖weight a f y‖ + ‖weight b f y‖
  have hg : Integrable g :=
    (h.integrable_weight hc ha).norm.add (h.integrable_weight hc hb).norm
  refine ⟨∫ y, g y, integral_nonneg (fun y ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro s hs
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards with y
  simp only [g, norm_weight, norm_smul, Complex.norm_exp, neg_re, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total 0 y with hy | hy
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs.1) hy)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (neg_le_neg hs.2) hy))

end HasStrip

/-- Common strip of convergence for a function and its derivatives through order k. -/
structure SmoothStrip (f : ℝ → E) (l u : ℝ) (k : ℕ) : Prop where
  smooth : ContDiff ℝ k f
  bounds : ∀ i ≤ k, HasStrip (iteratedDeriv i f) l u

namespace SmoothStrip

variable {a b : ℝ} {k : ℕ}

theorem mono (h : SmoothStrip f l u k) {m : ℕ} (hm : m ≤ k) : SmoothStrip f l u m :=
  ⟨h.smooth.of_le (by exact_mod_cast hm), fun i hi ↦ h.bounds i (hi.trans hm)⟩

theorem strip (h : SmoothStrip f l u k) : HasStrip f l u := by
  simpa using h.bounds 0 (Nat.zero_le _)

theorem deriv (h : SmoothStrip f l u (k + 1)) : SmoothStrip (deriv f) l u k := by
  refine ⟨ContDiff.deriv' (by simpa using h.smooth), fun j hj ↦ ?_⟩
  simpa only [iteratedDeriv_succ'] using h.bounds (j+1) (Nat.succ_le_succ hj)

theorem of_one (hc : ContDiff ℝ 1 f) (h : HasStrip f l u) (hd : HasStrip (_root_.deriv f) l u) :
    SmoothStrip f l u 1 := by
  refine ⟨by simpa using hc, fun j hj ↦ ?_⟩
  interval_cases j <;> simp [h, hd]

/-- Repeated integration by parts gives decay of the full complex argument.
The added one makes the bound valid also at zero. -/
theorem exists_norm_le_div_pow (h : SmoothStrip f l u k)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b →
      ‖bilateral f s‖ ≤ C / (‖s‖ + 1)^k := by
  induction k generalizing f with
  | zero =>
    simpa using h.strip.exists_norm_bound h.smooth.continuous ha hb
  | succ k ih =>
    obtain ⟨B, hB, hb'⟩ := ih (h.mono (Nat.le_succ _))
    obtain ⟨D, hD, hd'⟩ := ih h.deriv
    refine ⟨D+B, by positivity, fun s hs ↦ (le_div_iff₀ (by positivity)).mpr ?_⟩
    have ht : s.re ∈ Ioo l u := ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hc : ContDiff ℝ 1 f := by simpa using (h.mono (Nat.succ_pos k)).smooth
    have hle := hd' s hs
    rw [h.strip.bilateral_deriv h.deriv.strip hc ht, norm_smul] at hle
    have hsum := add_le_add ((le_div_iff₀ (by positivity)).mp hle)
      ((le_div_iff₀ (by positivity)).mp (hb' s hs))
    rw [pow_succ]
    linarith

end SmoothStrip

end LaplaceTransform
