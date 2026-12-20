/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm.L2
public import ReasLib.MeasureTheory.Function.AnalyticRepresentative
public import ReasLib.MeasureTheory.Function.ContDiffRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smooth and analytic regularity of Gaussian Fredholm blur

The Gaussian blur of a real square-integrable input on the unit interval
has a representative that is real analytic on the entire real line. The
proof extends the Gaussian kernel to a complex evaluation variable and
differentiates the integral under a local integrable bound. The result
covers every real amplitude and width using Lean's total real division.

The Gaussian kernel and the pointwise blur are globally infinitely
differentiable, so the pointwise blur also gives a globally smooth
representative of the output class.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1.
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Fredholm1D

private theorem exists_norm_bound_on_closedBall_prod_Icc (K : ℂ × ℝ → ℂ)
    (hK : Continuous K) (w : ℂ) :
    ∃ M : ℝ, ∀ v ∈ Metric.closedBall w 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖K (v, t)‖ ≤ M := by
  have hcompact : IsCompact (Metric.closedBall w 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall w 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hK.norm.continuousOn
  exact ⟨M, fun v hv t ht ↦ hM ⟨(v, t), ⟨hv, ht⟩, rfl⟩⟩

/-- For every real amplitude and width, the Gaussian blur of an `L²(0, 1)` datum has
a representative that is real analytic on all of `ℝ`. -/
theorem gaussianBlurL2_hasAnalyticRepresentative (C γ : ℝ)
    (z : Lp ℝ 2 unitIntervalMeasure) :
    Lp.HasAnalyticRepresentativeOn unitIntervalMeasure Set.univ (gaussianBlurL2 C γ z) := by
  refine (Lp.hasAnalyticRepresentativeOn_iff _ _ _).2
    ⟨gaussianBlurFunction C γ z, gaussianBlurFunction_memLp C γ z,
      (gaussianBlurL2_apply C γ z).symm, ?_⟩
  let d : ℂ := ↑((2 : ℝ) * γ ^ 2)
  let K (w : ℂ) (t : ℝ) : ℂ := (C : ℂ) * Complex.exp (-((w - t) ^ 2) * d⁻¹)
  let K' (w : ℂ) (t : ℝ) : ℂ :=
    (C : ℂ) * (Complex.exp (-((w - t) ^ 2) * d⁻¹) * (-(2 * (w - t)) * d⁻¹))
  let F (w : ℂ) : ℂ := ∫ t, K w t * (z t : ℂ) ∂unitIntervalMeasure
  have hK : Continuous (fun p : ℂ × ℝ ↦ K p.1 p.2) := by
    dsimp [K]
    fun_prop
  have hK' : Continuous (fun p : ℂ × ℝ ↦ K' p.1 p.2) := by
    dsimp [K']
    fun_prop
  have hz : Integrable z unitIntervalMeasure := by
    change Integrable z (volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hzLp : MemLp z 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := Lp.memLp z
    exact hzLp.integrable (by norm_num)
  have hz_meas : AEStronglyMeasurable (fun t ↦ (z t : ℂ)) unitIntervalMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have ht_ae : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun _ ht ↦
      ⟨ht.1.le, ht.2.le⟩
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun t ↦ K w t * (z t : ℂ))
      unitIntervalMeasure :=
    (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hz_meas
  have hint (w : ℂ) : Integrable (fun t ↦ K w t * (z t : ℂ)) unitIntervalMeasure := by
    obtain ⟨M, hM⟩ := exists_norm_bound_on_closedBall_prod_Icc _ hK w
    refine (hz.norm.const_mul M).mono' (hmeas w) ?_
    filter_upwards [ht_ae] with t ht
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM w (Metric.mem_closedBall_self zero_le_one) t ht)
      (norm_nonneg _)
  have hF : Differentiable ℂ F := by
    intro w
    obtain ⟨M, hM⟩ := exists_norm_bound_on_closedBall_prod_Icc _ hK' w
    have hbound : ∀ᵐ t ∂unitIntervalMeasure, ∀ v ∈ Metric.closedBall w 1,
        ‖K' v t * (z t : ℂ)‖ ≤ M * ‖z t‖ := by
      filter_upwards [ht_ae] with t ht v hv
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM v hv t ht) (norm_nonneg _)
    have hderiv (t : ℝ) (v : ℂ) :
        HasDerivAt (fun u : ℂ ↦ K u t * (z t : ℂ)) (K' v t * (z t : ℂ)) v := by
      have hsub := (hasDerivAt_id v).sub_const (t : ℂ)
      have hexp := ((hsub.fun_pow 2).neg.mul_const d⁻¹).cexp
      simpa [K, K'] using ((hexp.const_mul (C : ℂ)).mul_const (z t : ℂ))
    have hmeas' : AEStronglyMeasurable (fun t ↦ K' w t * (z t : ℂ)) unitIntervalMeasure :=
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hz_meas
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds w zero_lt_one) (Filter.Eventually.of_forall hmeas) (hint w)
      hmeas' hbound (hz.norm.const_mul M)
      (Filter.Eventually.of_forall fun t v _ ↦ hderiv t v)).2.differentiableAt
  have hreal : gaussianBlurFunction C γ z = fun x ↦ Complex.reCLM (F (Complex.ofRealCLM x)) := by
    funext x
    rw [gaussianBlurFunction_apply]
    change (∫ t, gaussianKernel C γ (x - t) * z t ∂unitIntervalMeasure) =
      Complex.reCLM (∫ t, K (x : ℂ) t * (z t : ℂ) ∂unitIntervalMeasure)
    rw [← Complex.reCLM.integral_comp_comm (hint (x : ℂ))]
    apply integral_congr_ae
    filter_upwards with t
    have hcast : K (x : ℂ) t * (z t : ℂ) =
        ((gaussianKernel C γ (x - t) * z t : ℝ) : ℂ) := by
      simp only [K, d, gaussianKernel_apply, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_inv]
    rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hreal]
  intro x _
  have ha : AnalyticAt ℝ F (Complex.ofRealCLM x) :=
    (hF.analyticAt (Complex.ofRealCLM x)).restrictScalars
  have hRe : AnalyticAt ℝ (Complex.reCLM ∘ F) (Complex.ofRealCLM x) :=
    (Complex.reCLM.analyticAt (F (Complex.ofRealCLM x))).comp ha
  exact (hRe.compContinuousLinearMap (u := Complex.ofRealCLM)).contDiffAt.contDiffWithinAt

/-- The Gaussian kernel is infinitely differentiable. -/
theorem gaussianKernel_contDiff (C γ : ℝ) : ContDiff ℝ ∞ (gaussianKernel C γ) := by
  show ContDiff ℝ ∞ (fun x : ℝ => C * Real.exp (-(x ^ 2) / (2 * γ ^ 2)))
  refine (contDiff_const.mul (Real.contDiff_exp.comp ?_)).of_le (le_top)
  fun_prop

set_option maxHeartbeats 1000000 in
/-- The Gaussian blur of an `L²(0, 1)` datum is infinitely differentiable. -/
theorem gaussianBlurFunction_contDiff (C γ : ℝ)
    (z : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    ContDiff ℝ ∞ (gaussianBlurFunction C γ z) := by
  have hK : ContDiff ℝ ∞ (gaussianKernel C γ) := gaussianKernel_contDiff C γ
  rw [contDiff_iff_contDiffAt]
  intro x₀
  -- Cut the Gaussian kernel off smoothly on a window that contains `x - t` for `x` near `x₀`
  -- and `t ∈ (0, 1)`; the blur then agrees with a compactly supported convolution.
  let R : ℝ := |x₀| + 2
  let ψ₀ : ContDiffBump (0 : ℝ) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℝ := ⇑ψ₀
  let g : ℝ → ℝ := fun s => gaussianKernel C γ s * ψ s
  have hψc : ContDiff ℝ ∞ ψ := ψ₀.contDiff (n := (⊤ : ℕ∞))
  have hg : ContDiff ℝ ∞ g := hK.mul hψc
  have hgsupp : HasCompactSupport g := ψ₀.hasCompactSupport.mul_left
  have hf : MeasureTheory.LocallyIntegrable (z : ℝ → ℝ) unitIntervalMeasure :=
    (MeasureTheory.MemLp.integrable (q := 2) (by norm_num)
      (MeasureTheory.Lp.memLp z)).locallyIntegrable
  have hconv : ContDiff ℝ ∞ (MeasureTheory.convolution (z : ℝ → ℝ) g
      (ContinuousLinearMap.mul ℝ ℝ) unitIntervalMeasure) :=
    HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ)
      (μ := unitIntervalMeasure) hgsupp hf hg
  have hae : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalMeasure]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
  have heq : gaussianBlurFunction C γ z
      =ᶠ[𝓝 x₀] MeasureTheory.convolution (z : ℝ → ℝ) g
        (ContinuousLinearMap.mul ℝ ℝ) unitIntervalMeasure := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with x hx
    rw [gaussianBlurFunction_apply, MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with t ht
    -- On the window the bump equals `1`, so the cutoff is invisible.
    have ht1 : |t| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx1 : |x - x₀| < 1 := by
      rw [← Real.dist_eq]
      exact hx
    have hψ1 : ψ (x - t) = 1 := by
      show ψ₀ (x - t) = 1
      apply ContDiffBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h2 : |x₀ - t| ≤ |x₀| + |t| := by
        have hsplit : x₀ - t = x₀ + -t := by ring
        rw [hsplit]
        calc |x₀ + -t| ≤ |x₀| + |-t| := abs_add_le _ _
          _ = |x₀| + |t| := by rw [abs_neg]
      have hsplit : x - t = (x - x₀) + (x₀ - t) := by ring
      rw [hsplit]
      have h1 : |(x - x₀) + (x₀ - t)| ≤ |x - x₀| + |x₀ - t| := abs_add_le _ _
      have h3 : (0 : ℝ) ≤ |x₀| := abs_nonneg x₀
      change |(x - x₀) + (x₀ - t)| ≤ |x₀| + 2
      linarith
    show gaussianKernel C γ (x - t) * (z : ℝ → ℝ) t
        = (z : ℝ → ℝ) t * (gaussianKernel C γ (x - t) * ψ (x - t))
    rw [hψ1, mul_one]
    ring
  exact hconv.contDiffAt.congr_of_eventuallyEq heq

/-- The Gaussian `L²(0, 1)` blur has a globally smooth representative. -/
theorem gaussianBlurL2_hasSmoothRepresentative (C γ : ℝ)
    (z : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    MeasureTheory.Lp.HasContDiffRepresentativeOn unitIntervalMeasure Set.univ (gaussianBlurL2 C γ z) := by
  refine ⟨gaussianBlurFunction C γ z, gaussianBlurFunction_memLp C γ z, ?_, ?_⟩
  · exact (gaussianBlurL2_apply C γ z).symm
  · exact (gaussianBlurFunction_contDiff C γ z).contDiffOn

/-- For any real amplitude `C` and width parameter `γ`, a real `L²(0, 1)` class
`fTrue` in the range of the adjoint Gaussian blur has a representative that is
infinitely differentiable on all of `ℝ`. Self-adjointness identifies this range
with the range of the Gaussian blur, whose outputs have smooth representatives. -/
theorem sourceCondition_hasSmoothRepresentative (C γ : ℝ)
    (fTrue z : MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    (h_source : fTrue = ContinuousLinearMap.adjoint (gaussianBlurL2 C γ) z) :
    MeasureTheory.Lp.HasContDiffRepresentativeOn unitIntervalMeasure Set.univ fTrue := by
  -- Rewrite the source condition through self-adjointness, then apply smoothing.
  rw [h_source, gaussianBlurL2_adjoint_eq]
  exact gaussianBlurL2_hasSmoothRepresentative C γ z

end Fredholm1D
