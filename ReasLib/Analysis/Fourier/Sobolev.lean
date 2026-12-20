/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Decay
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ReasLib.Analysis.Calculus.SmoothCutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier decay and approximation in W^{2,1}

The graph norm consisting of the L¹ norms of a function and its second
derivative bounds its Fourier transform at every frequency. Smooth cutoffs
approximate functions with integrable derivatives in this norm.
-/

@[expose] public section

open Real Complex MeasureTheory FourierTransform Filter Topology SchwartzMap
open scoped ContDiff Distributions
local notation "ℝₒ" => (⊤ : TopologicalSpace.Opens ℝ)

namespace Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E}

theorem norm_fourier_le_of_deriv (hf : Integrable f) (hd : Differentiable ℝ f)
    (hd1 : Integrable (deriv f)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 f w‖ ≤ (∫ x, ‖deriv f x‖) / (2 * π * |w|) := by
  have h := norm_fourier_le_integral_norm (deriv f) w
  rw [fourier_deriv hf hd hd1] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [norm_smul, norm_mul] using h

theorem norm_fourier_le_of_secondDeriv (hf : Integrable f) (hd : Differentiable ℝ f)
    (hd1 : Integrable (deriv f)) (hd' : Differentiable ℝ (deriv f))
    (hd2 : Integrable (deriv (deriv f))) (w : ℝ) (hw : w ≠ 0) :
    ‖𝓕 f w‖ ≤ ((4 * π ^ 2)⁻¹ * ∫ x, ‖deriv (deriv f) x‖) / w ^ 2 := by
  have h := norm_fourier_le_of_deriv hd1 hd' hd2 hw
  rw [fourier_deriv hf hd hd1] at h
  simp [norm_smul] at h
  rw [le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
  convert h using 1
  rw [← sq_abs w]
  ring

theorem norm_integral_mul_exp_le_of_deriv
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * Complex.exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_of_deriv hg hdiff hg' hw
  have heq :
      (∫ y, g y * Complex.exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]

end Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

namespace TestFunction
/-- Dilation by R, extended by zero for the singular scale. -/
noncomputable def scale (g : 𝓓^{n}(ℝₒ, E)) (R : ℝ) : 𝓓^{n}(ℝₒ, E) := by
  by_cases h : R = 0
  · exact 0
  · refine ⟨fun x => g (R⁻¹ • x), ?_, ?_, Set.subset_univ _⟩
    · exact g.contDiff.comp (contDiff_const_smul R⁻¹)
    · exact g.hasCompactSupport.comp_smul (inv_ne_zero h)

end TestFunction

namespace FourierTransform

/-- Cⁿ functions on the line, with all derivatives through order n integrable. -/
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    have he : iteratedDeriv k (⇑f - ⇑g) = iteratedDeriv k f - iteratedDeriv k g := by
      funext x
      exact iteratedDeriv_sub (hf.contDiffAt) (hg.contDiffAt)
    simpa only [← he] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_schwartzMap {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def ofSchwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_schwartzMap

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.ofSchwartz

noncomputable def ofTestFunction (f : 𝓓^{(2 : ℕ)}(ℝₒ, ℂ)) : W21 := by
  refine ⟨f, f.contDiff, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  | 1 => simpa using (f.contDiff.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.hasCompactSupport.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.contDiff.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.hasCompactSupport.deriv.deriv

noncomputable instance : Coe (𝓓^{(2 : ℕ)}(ℝₒ, ℂ)) W21 where coe := ofTestFunction

noncomputable instance : HMul (𝓓^{(2 : ℕ)}(ℝₒ, ℝ)) W21 (𝓓^{(2 : ℕ)}(ℝₒ, ℂ)) where
  hMul g f := ⟨fun t ↦ (g t : ℂ) * f t, (Complex.ofRealCLM.contDiff.comp g.contDiff).mul f.smooth,
    (g.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).mul_right, Set.subset_univ _⟩

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl


theorem norm_fourier_le (f : W21) (u : ℝ) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  change _ ≤ W21.norm _ * _
  simpa only [W21.norm, Real.norm_eq_abs, sq_abs, div_eq_mul_inv] using
    Real.norm_fourier_le_one_add_sq (Real.norm_fourier_le_of_secondDeriv f.hf
      f.differentiable f.hf' f.deriv.differentiable f.hf'') u

theorem integrable_fourier (f : W21) : Integrable (𝓕 (f : ℝ → ℂ)) :=
  Real.integrable_fourier_of_div_sq f.hf (Real.norm_fourier_le_of_secondDeriv f.hf
    f.differentiable f.hf' f.deriv.differentiable f.hf'')

end W21

private theorem integral_norm_le_pi_mul {A : ℝ} {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) :
    ∫ t, ‖f t‖ ≤ π * A := by
  have l1 : Integrable (fun x ↦ A * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul A
  simp_rw [← integral_univ_inv_one_add_sq, mul_comm, ← integral_const_mul]
  exact integral_mono (l1.mono' hf (Eventually.of_forall h)).norm l1 h

theorem W21.norm_fourier_le_of_decay {A : ℝ} (f : W21) (hA : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv (deriv f) t‖ ≤ A / (1 + t ^ 2)) (u) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  have l0 : 1 * (4 * π)⁻¹ * A = (4 * π ^ 2)⁻¹ * (π * A) := by field_simp
  have l1 : ∫ (v : ℝ), ‖f v‖ ≤ π * A := by
    apply integral_norm_le_pi_mul f.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA
  have l2 : ∫ (v : ℝ), ‖deriv (deriv f) v‖ ≤ π * A := by
    apply integral_norm_le_pi_mul f.deriv.deriv.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA'
  apply W21.norm_fourier_le f u |>.trans
  change W21.norm _ * _ ≤ _
  simp_rw [W21.norm, div_eq_mul_inv, add_mul, l0] ; gcongr

theorem W21.tendsto_norm_sub_scale_mul (f : W21) (g : 𝓓^{(2 : ℕ)}(ℝₒ, ℝ))
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hg₀ : g 0 = 1) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := deriv (g : ℝ → ℝ)
  let g'' := deriv g'
  have dg t : HasDerivAt g (g' t) t :=
    (g.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have cg' : ContDiff ℝ 1 g' := g.contDiff.iterate_deriv' 1 1
  have dg' t : HasDerivAt g' (g'' t) t :=
    (cg'.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have cg'' : Continuous g'' := cg'.continuous_deriv le_rfl
  let h R v := 1 - g (R⁻¹ * v)
  let h' R v := -(R⁻¹ * g' (R⁻¹ * v))
  let h'' R v := -(R⁻¹ * (R⁻¹ * g'' (R⁻¹ * v)))
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    simpa only [h, h', mul_comm R⁻¹, Function.comp_def, one_mul] using!
      ((dg _).comp v ((hasDerivAt_id' v).const_mul R⁻¹)).const_sub 1
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := by
    simpa only [h', h'', mul_comm R⁻¹, Function.comp_def, one_mul] using!
      (((dg' _).comp v ((hasDerivAt_id' v).const_mul R⁻¹)).const_mul R⁻¹).neg
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun v ↦ (dh R v).continuousAt)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) :=
    continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun v ↦ (dh' R v).continuousAt)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := by unfold h''; fun_prop
  have hh1 R v : |h R v| ≤ 1 := by
    rw [abs_le]
    unfold h
    constructor <;> linarith [(hg (R⁻¹ * v)).1, (hg (R⁻¹ * v)).2]
  have vR v : Tendsto (fun R : ℝ => R⁻¹ * v) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const v
  have eh v : Tendsto (fun R ↦ h R v) atTop (𝓝 0) := by
    simpa [h, Function.comp_def, hg₀] using!
      ((g.continuous.tendsto 0).comp (vR v)).const_sub 1
  suffices ht : Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0) by
    refine ht.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with R hR
    change W21.norm _ = W21.norm _
    congr 1
    funext v
    change ((h R v : ℂ) * f v) = f v - (g.scale R v : ℂ) * f v
    simp [h, TestFunction.scale, hR, sub_mul]
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      simpa only [F, zero_mul, norm_zero, ofReal_zero] using!
        ((eh v).ofReal.mul_const (f v)).norm
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨y, my⟩ := cg'.continuous.norm.exists_forall_ge_of_hasCompactSupport
      g.hasCompactSupport.deriv.norm
    obtain ⟨z, mz⟩ := cg''.norm.exists_forall_ge_of_hasCompactSupport
      g.hasCompactSupport.deriv.deriv.norm
    let c1 := ‖g' y‖
    let c2 := ‖g'' z‖
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      refine Eventually.of_forall fun v ↦ ?_
      have hr : |R⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity : 0 < R⁻¹)]
        exact inv_le_one_of_one_le₀ hR
      have hc1 : |h' R v| ≤ c1 := by
        unfold h'
        rw [abs_neg, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (my _)
      have hc2 : |h'' R v| ≤ c2 := by
        unfold h''
        rw [abs_neg, abs_mul, abs_mul]
        exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr).trans
          ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (mz _))
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have h1 : Tendsto (fun R ↦ h' R v) atTop (𝓝 0) := by
        simpa [h', Function.comp_def] using!
          (tendsto_inv_atTop_zero.mul ((cg'.continuous.tendsto 0).comp (vR v))).neg
      have h2 : Tendsto (fun R ↦ h'' R v) atTop (𝓝 0) := by
        simpa [h'', Function.comp_def] using!
          (tendsto_inv_atTop_zero.mul
            (tendsto_inv_atTop_zero.mul ((cg''.tendsto 0).comp (vR v)))).neg
      simpa only [F, ofReal_zero, zero_mul, mul_zero, add_zero, norm_zero] using!
        (((h2.ofReal.mul_const (f v)).add
          ((h1.ofReal.const_mul 2).mul_const (f' v))).add
          ((eh v).ofReal.mul_const (f'' v))).norm
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4


/-- Every function in W^{2,1} admits compactly supported C² approximants in
the same graph norm. -/
theorem W21.exists_testFunction_approximation (f : W21) :
    ∃ F : ℝ → 𝓓^{(2 : ℕ)}(ℝₒ, ℂ),
      Tendsto (fun R ↦ ‖f - F R‖) atTop (𝓝 0) := by
  obtain ⟨g, hd, hc, hl, hu, _⟩ :=
    Real.exists_smooth_cutoff (a := -2) (b := 0) (c := 0) (d := 2)
      (by norm_num) (by norm_num)
  let G : 𝓓^{(2 : ℕ)}(ℝₒ, ℝ) := ⟨g, hd.of_le (by norm_cast), hc, Set.subset_univ _⟩
  have hG (x) : 0 ≤ G x ∧ G x ≤ 1 :=
    ⟨(Set.indicator_nonneg (by simp) x).trans (hl x),
      (hu x).trans (Set.indicator_le_self' (by simp) x)⟩
  have hG0 : G 0 = 1 := le_antisymm (hG 0).2 (by simpa [G] using hl 0)
  exact ⟨_, f.tendsto_norm_sub_scale_mul G hG hG0⟩

end FourierTransform
