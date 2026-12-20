/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.MeasureTheory.Function.LpConvergence
import ReasLib.Probability.Entropy.Functional
import ReasLib.StatisticalLearning.GaussianSobolevDense.Density
import ReasLib.StatisticalLearning.GaussianLSI.Entropy
import ReasLib.StatisticalLearning.GaussianLSI.OneDimGLSICompSmo
import ReasLib.StatisticalLearning.GaussianPoincare.TaylorBound
import ReasLib.StatisticalLearning.ConvergenceL1Subseq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# One-Dimensional Gaussian Log-Sobolev Inequality

For the standard Gaussian measure `γ` on ℝ, the entropy of the pointwise square
of a differentiable function with continuous Fréchet derivative in Gaussian
`W^{1,2}(γ)` is at most twice the integral of the squared derivative norm.
Smooth compactly supported approximations give convergence of the squared
functions in L¹ and of the gradient energies. Fatou's lemma passes the
entropy bound to the limit.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace GaussianSobolevReal

open LogSobolev

noncomputable section

/-! ## Sobolev convergence -/

/-- Sobolev norm convergence implies L² norm convergence. -/
private lemma tendsto_eLpNorm_sub_of_sobolev (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0) := by
  have h_tend_sq :
      Tendsto (fun k => eLpNorm (f - g k) 2 μ ^ 2) atTop (nhds 0) := by
    have h_le : ∀ k,
        eLpNorm (f - g k) 2 μ ^ 2 ≤ GaussianSobolevNormSqReal (f - g k) μ := by
      intro k
      simp [GaussianSobolevNormSqReal]
    have h_nonneg : ∀ k, (0 : ℝ≥0∞) ≤ eLpNorm (f - g k) 2 μ ^ 2 := by
      intro k
      exact bot_le
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun k => GaussianSobolevNormSqReal (f - g k) μ)
        (tendsto_const_nhds) h_tend h_nonneg h_le
  rw [ENNReal.tendsto_nhds_zero] at h_tend_sq ⊢
  intro ε hε
  have hε' : 0 < ε ^ 2 := by
    have hε0 : ε ≠ 0 := ne_of_gt hε
    simpa [pow_two] using ENNReal.mul_pos hε0 hε0
  have h_eventually := h_tend_sq (ε ^ 2) hε'
  filter_upwards [h_eventually] with k hk
  exact (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).1 hk

/-- Sobolev convergence implies L² convergence of gradients. -/
private lemma tendsto_eLpNorm_fderiv_sub_of_sobolev (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_diff : Differentiable ℝ f) (hg_diff : ∀ k, Differentiable ℝ (g k))
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
      atTop (nhds 0) := by
  have h_tend_sq :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2) atTop (nhds 0) := by
    have h_le : ∀ k,
        eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2 ≤
          GaussianSobolevNormSqReal (f - g k) μ := by
      intro k
      simp [GaussianSobolevNormSqReal]
    have h_nonneg : ∀ k, (0 : ℝ≥0∞) ≤ eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2 := by
      intro k
      exact bot_le
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun k => GaussianSobolevNormSqReal (f - g k) μ)
        (tendsto_const_nhds) h_tend h_nonneg h_le
  have h_tend_grad :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ) atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero] at h_tend_sq ⊢
    intro ε hε
    have hε' : 0 < ε ^ 2 := by
      have hε0 : ε ≠ 0 := ne_of_gt hε
      simpa [pow_two] using ENNReal.mul_pos hε0 hε0
    have h_eventually := h_tend_sq (ε ^ 2) hε'
    filter_upwards [h_eventually] with k hk
    exact (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).1 hk
  refine h_tend_grad.congr' ?_
  filter_upwards with k
  have h_eq :
      (fun x => ‖fderiv ℝ (f - g k) x‖) =
        fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖ := by
    funext x
    have h_sub : fderiv ℝ (f - g k) x = fderiv ℝ f x - fderiv ℝ (g k) x := by
      exact fderiv_sub (hf_diff x) (hg_diff k x)
    simp [h_sub]
  simp [h_eq]

/-- Convergence of squared gradient integrals under Sobolev approximation. -/
private lemma tendsto_integral_norm_fderiv_sq_of_sobolev (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_diff : Differentiable ℝ f)
    (hg_diff : ∀ k, Differentiable ℝ (g k))
    (hg_grad_cont : ∀ k, Continuous (fun x => fderiv ℝ (g k) x))
    (hf_mem : MemLp (fun x => ‖fderiv ℝ f x‖) 2 μ)
    (hg_mem : ∀ k, MemLp (fun x => ‖fderiv ℝ (g k) x‖) 2 μ)
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) atTop
      (nhds (∫ x, ‖fderiv ℝ f x‖^2 ∂μ)) := by
  have h_grad_tend :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
        atTop (nhds 0) :=
    tendsto_eLpNorm_fderiv_sub_of_sobolev f g μ hf_diff hg_diff h_tend
  have h_norm_tend :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ)
        atTop (nhds 0) := by
    have h_le : ∀ k,
        eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ ≤
          eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ := by
      intro k
      have hmeas : AEStronglyMeasurable
          (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) μ :=
        hf_mem.aestronglyMeasurable.sub (hg_mem k).aestronglyMeasurable
      refine eLpNorm_mono_ae hmeas ?_
      refine Eventually.of_forall ?_
      intro x
      simpa [Real.norm_eq_abs] using
        (abs_norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ (g k) x))
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
        (tendsto_const_nhds) h_grad_tend (by intro k; exact bot_le) h_le
  have hg_cont_norm : ∀ k, Continuous (fun x => ‖fderiv ℝ (g k) x‖) :=
    fun k => continuous_norm.comp (hg_grad_cont k)
  have h_sq_tend :
      Tendsto
        (fun k =>
          eLpNorm (fun x => (‖fderiv ℝ (g k) x‖)^2 - (‖fderiv ℝ f x‖)^2) (1 : ENNReal) μ)
        atTop (nhds 0) := by
    simpa using
      (tendsto_eLpNorm_sq_sub_of_tendsto_L2
        (f := fun x => ‖fderiv ℝ f x‖) (g := fun k x => ‖fderiv ℝ (g k) x‖) (μ := μ)
        (fun k => (hg_cont_norm k).aestronglyMeasurable) hf_mem h_norm_tend)
  have h_int_g : ∀ᶠ k in atTop, Integrable (fun x => ‖fderiv ℝ (g k) x‖^2) μ :=
    Eventually.of_forall (fun k => (hg_mem k).integrable_sq)
  have h_int_tend :=
    tendsto_integral_of_L1' (f := fun x => ‖fderiv ℝ f x‖^2)
      h_int_g h_sq_tend
  simpa using h_int_tend

/-! ## Compact support -/

/-- The entropy density of the square of a continuous, compactly supported
function is integrable under a measure finite on compact sets. -/
private lemma integrable_phi_sq_of_compactSupport {g : ℝ → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ]
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x => (g x)^2 * Real.log ((g x)^2)) μ := by
  have h_cont : Continuous (fun x => (g x)^2 * Real.log ((g x)^2)) :=
    Real.continuous_mul_log.comp (hg_cont.pow 2)
  have h_supp : HasCompactSupport (fun x => (g x)^2 * Real.log ((g x)^2)) :=
    hg_supp.comp_left (g := fun t : ℝ => t^2 * Real.log (t^2))
      (by simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul])
  exact h_cont.integrable_of_hasCompactSupport h_supp

/-! ## Gaussian log-Sobolev inequality -/

/-- If `f` belongs to Gaussian `W^{1,2}(γ)` for the standard Gaussian measure
`γ` on ℝ, is differentiable, and has continuous Fréchet derivative, then
`Ent_γ(f²) ≤ 2 ∫ ‖f'‖² dγ`. -/
theorem gaussian_logSobolev_W12_real {f : ℝ → ℝ}
    (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    LogSobolev.entropy GaussianPoincare.stdGaussianMeasure (fun x => (f x)^2) ≤
      2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂GaussianPoincare.stdGaussianMeasure := by
  classical
  let μ : Measure ℝ := gaussianReal 0 1
  obtain ⟨g, hg_smooth, hg_supp, h_sob_tend⟩ :=
    exists_smooth_compactSupport_seq_tendsto_real f hf hf_diff hf_grad_cont
  let q : ℝ → ℝ := fun x => (f x)^2
  let qk : ℕ → ℝ → ℝ := fun k x => (g k x)^2
  have h_L2 : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0) :=
    tendsto_eLpNorm_sub_of_sobolev f g μ h_sob_tend
  have h_L1 : Tendsto (fun k => eLpNorm (qk k - q) 1 μ) atTop (nhds 0) :=
    tendsto_eLpNorm_sq_sub_of_tendsto_L2 f g μ
      (fun k => (hg_smooth k).continuous.aestronglyMeasurable) hf.1 h_L2
  have h_int_q : Integrable q μ := hf.1.integrable_sq
  have h_int_qk (k : ℕ) : Integrable (qk k) μ := by
    have h_cont : Continuous (qk k) := (hg_smooth k).continuous.pow 2
    have h_supp : HasCompactSupport (qk k) :=
      (hg_supp k).comp_left (g := fun t : ℝ => t^2) (zero_pow (by decide))
    exact h_cont.integrable_of_hasCompactSupport h_supp
  have h_mass : Tendsto (fun k => ∫ x, qk k x ∂μ) atTop (nhds (∫ x, q x ∂μ)) :=
    tendsto_integral_of_L1' q (Eventually.of_forall h_int_qk) h_L1
  have h_density (k : ℕ) : Integrable (fun x => qk k x * Real.log (qk k x)) μ :=
    integrable_phi_sq_of_compactSupport μ (hg_smooth k).continuous (hg_supp k)
  have hg_compact : ∀ k, EfronSteinApp.CompactlySupportedSmooth (g k) := by
    intro k
    constructor
    · have h2_le : (2 : ℕ∞) ≤ ⊤ := le_top
      exact ContDiff.of_le (hg_smooth k) (WithTop.coe_le_coe.mpr h2_le)
    · exact hg_supp k
  have h_entropy_le :
      ∀ k, LogSobolev.entropy μ (qk k) ≤ 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ := by
    intro k
    exact GaussianLSI.gaussian_logSobolev_CompSmo_fderiv (f := g k) (hg_compact k)
  have h_grad_cont : ∀ k, Continuous (fun x => fderiv ℝ (g k) x) := by
    intro k
    have hg_contdiff1 : ContDiff ℝ 1 (g k) := (hg_smooth k).of_le (by simp)
    exact (contDiff_one_iff_fderiv.mp hg_contdiff1).2
  have hg_mem : ∀ k, MemLp (fun x => ‖fderiv ℝ (g k) x‖) 2 μ := by
    intro k
    obtain ⟨C, hC_nonneg, hC_bound⟩ := TaylorBound.deriv_bounded_of_compactlySupported (hg_compact k)
    have h_bound : ∀ x, ‖fderiv ℝ (g k) x‖ ≤ C := by
      intro x
      have h_norm : ‖fderiv ℝ (g k) x‖ = |deriv (g k) x| := by
        simpa only [Real.norm_eq_abs] using
          (norm_deriv_eq_norm_fderiv (f := g k) (x := x)).symm
      rw [h_norm]
      exact hC_bound x
    have h_aesm :
        AEStronglyMeasurable (fun x => ‖fderiv ℝ (g k) x‖) μ :=
      (h_grad_cont k).aestronglyMeasurable.norm
    have h_bdd : ∀ᵐ x ∂μ, (fun x => ‖fderiv ℝ (g k) x‖) x ∈ Set.Icc 0 C := by
      refine Eventually.of_forall ?_
      intro x
      exact ⟨norm_nonneg _, h_bound x⟩
    exact memLp_of_bounded h_bdd h_aesm 2
  have h_grad_int_tend :=
    tendsto_integral_norm_fderiv_sq_of_sobolev f g μ hf_diff
      (fun k => (hg_smooth k).differentiable (by simp)) h_grad_cont hf.2.norm hg_mem h_sob_tend
  obtain ⟨ns, hns_mono, h_ae⟩ :=
    exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
      (fun k => (h_int_qk k).aestronglyMeasurable) h_int_q.aestronglyMeasurable h_L1
  have hns_tend : Tendsto ns atTop atTop := hns_mono.tendsto_atTop
  have h_bound : LogSobolev.entropy μ q ≤ 2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂μ :=
    (integrable_mul_log_and_entropy_le_of_tendsto_ae
      (qk := fun k => qk (ns k)) (b := fun k => 2 * ∫ x, ‖fderiv ℝ (g (ns k)) x‖^2 ∂μ)
      h_int_q (fun k => h_int_qk (ns k))
      (Eventually.of_forall fun x => sq_nonneg (f x))
      (fun k => Eventually.of_forall fun x => sq_nonneg (g (ns k) x))
      h_ae (h_mass.comp hns_tend) (fun k => h_density (ns k))
      (Eventually.of_forall fun k => h_entropy_le (ns k))
      ((h_grad_int_tend.const_mul 2).comp hns_tend)).2
  exact h_bound

end

end GaussianSobolevReal
