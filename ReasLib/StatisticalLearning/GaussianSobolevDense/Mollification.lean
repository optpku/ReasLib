/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.GaussianSobolevDense.Defs
import ReasLib.StatisticalLearning.GaussianSobolevDense.Cutoff
import ReasLib.Analysis.Convolution.ProductMollifierLp

/-!
# Product mollification in Gaussian Sobolev space

Mollifying a radial cutoff of a differentiable function with continuous derivative gives
smooth, compactly supported approximants. For a fixed positive cutoff radius, the function
and Fréchet derivative errors tend to zero in Gaussian L², giving the squared Sobolev limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal Topology

namespace GaussianSobolev

variable {n : ℕ}

/-- Multiplying by the smooth radial cutoff at radius `R > 0` confines the topological
support of the product to the closed ball of radius `2 * R`. -/
private lemma cutoff_product_support {f : E n → ℝ} {R : ℝ} (hR : 0 < R) :
    tsupport (f * smoothCutoffR R) ⊆ Metric.closedBall 0 (2 * R) := by
  apply subset_trans tsupport_mul_subset_right
  unfold tsupport
  rw [Metric.isClosed_closedBall.closure_subset_iff]
  exact smoothCutoffR_support_subset hR

/-- For positive cutoff radius and scale, mollifying the radially cut off locally
volume-integrable function gives a smooth function with compact support. -/
lemma mollify_cutoff_smooth_compactSupport (f : E n → ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf_int : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε (f * smoothCutoffR R)) ∧
    HasCompactSupport (mollify ε (f * smoothCutoffR R)) := by
  constructor
  · apply mollify_smooth _ hε
    rw [MeasureTheory.locallyIntegrable_iff]
    intro K hK
    have hf_K : IntegrableOn f K volume := hf_int.integrableOn_isCompact hK
    apply Integrable.mono hf_K
    · exact (hf_int.aestronglyMeasurable.mul
        (smoothCutoffR_contDiff hR).continuous.aestronglyMeasurable).restrict
    · filter_upwards with x
      simp only [Pi.mul_apply, Real.norm_eq_abs]
      calc |f x * smoothCutoffR R x|
          = |f x| * |smoothCutoffR R x| := abs_mul _ _
        _ ≤ |f x| * 1 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_of_nonneg (smoothCutoffR_nonneg R x)]
            exact smoothCutoffR_le_one R x
        _ = |f x| := mul_one _
  · have h_mollify_supp :=
      tsupport_mollify_subset_closedBall (by positivity : 0 ≤ 2 * R)
        (cutoff_product_support (f := f) hR) hε
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (2 * R + ε * Real.sqrt n))
    intro x hx
    exact h_mollify_supp (subset_closure hx)

/-- A continuous function supported in the closed ball of radius `2 * R` is approximated
by product mollification in Gaussian L² as the scale tends to zero from above. -/
lemma mollify_L2_convergence_gaussian_continuous {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  exact tendsto_eLpNorm_mollify_sub (stdGaussianE n) hg_cont
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      (fun _ hx => hg_supp (subset_closure hx)))

/-- For a differentiable function supported in the closed ball of radius `2 * R` with
continuous derivative, the operator norm of the derivative error after product mollification
tends to zero in Gaussian L² as the scale tends to zero from above. -/
lemma gradient_L2_convergence_gaussian {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : Continuous (fun x => fderiv ℝ g x))
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_fderiv.mpr ⟨hg_diff, hg_grad_cont⟩
  have hg_compact : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      (fun _ hx => hg_supp (subset_closure hx))
  refine (tendsto_eLpNorm_fderiv_mollify_sub (stdGaussianE n) hg_c1 hg_compact).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmeas : AEStronglyMeasurable (fderiv ℝ (mollify ε g) - fderiv ℝ g)
      (stdGaussianE n) := ((mollify_smooth hg_c1.continuous.locallyIntegrable hε).continuous_fderiv
    (by simp)).aestronglyMeasurable.sub hg_grad_cont.aestronglyMeasurable
  exact (eLpNorm_norm _ hmeas).symm

/-- For a fixed positive cutoff radius, product mollification of the radial cutoff of a
differentiable function with continuous derivative converges in the squared Gaussian
`W¹˒²` Sobolev seminorm as the scale tends to zero from above. -/
lemma tendsto_mollify_W12 {n : ℕ} (f : E n → ℝ) {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    Filter.Tendsto (fun ε =>
        GaussianSobolevNormSq n (mollify ε (f * smoothCutoffR R) - f * smoothCutoffR R) (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set g := f * smoothCutoffR R
  have hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R) := cutoff_product_support hR
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_one_iff_fderiv.mpr ⟨hf_diff, hf_grad_cont⟩).mul
      ((smoothCutoffR_contDiff hR).of_le (by simp))
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable one_ne_zero
  have hg_grad_cont : Continuous (fderiv ℝ g) := hg_c1.continuous_fderiv one_ne_zero
  have hg_cont : Continuous g := hg_diff.continuous
  have h_sq : Filter.Tendsto (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) (nhds 0) (nhds 0) := by
    have h_cont := ENNReal.continuous_pow 2
    have h := h_cont.tendsto (0 : ℝ≥0∞)
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
    exact h
  simp only [GaussianSobolevNormSq]
  have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
  rw [h0]
  apply Filter.Tendsto.add
  · have h_L2 : Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      mollify_L2_convergence_gaussian_continuous hR hg_cont hg_supp
    exact Filter.Tendsto.comp h_sq h_L2
  · have h_fderiv_eq : ∀ ε > 0, ∀ x,
        ‖fderiv ℝ (mollify ε g - g) x‖ = ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖ := by
      intro ε hε x
      congr 1
      have hm_diff : DifferentiableAt ℝ (mollify ε g) x := by
        have hg_int : LocallyIntegrable g volume := hg_cont.locallyIntegrable
        exact (mollify_smooth hg_int hε).differentiable
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) |>.differentiableAt
      have hg_diff_at : DifferentiableAt ℝ g x := hg_diff x
      rw [fderiv_sub hm_diff hg_diff_at]

    -- Now use gradient_L2_convergence_gaussian
    have h_grad : Filter.Tendsto
        (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      gradient_L2_convergence_gaussian hR hg_diff hg_grad_cont hg_supp

    -- Rewrite using h_fderiv_eq
    have h_eq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        eLpNorm (fun x => ‖fderiv ℝ (mollify ε g - g) x‖) 2 (stdGaussianE n) =
        eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      congr 1
      ext x
      exact h_fderiv_eq ε hε x

    -- Tendsto with eventually equal functions
    have h_grad' : Filter.Tendsto
        (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g - g) x‖) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      h_grad.congr' (h_eq.mono (fun _ h => h.symm))

    exact Filter.Tendsto.comp h_sq h_grad'

end GaussianSobolev
