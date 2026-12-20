/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.GaussianSobolevDense.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Real
import ReasLib.MeasureTheory.Function.LpSeminorm

/-!
# Cutoff Lemmas for Gaussian Sobolev Density

This file proves that smooth cutoff at infinity preserves convergence in W^{1,2}(γ).

## Main Results

* `cutoff_L2_convergence` - ‖f - f·χ_R‖_{L²(γ)} → 0 as R → ∞
* `cutoff_gradient_error_bound` - ‖(1-χ_R)∇f‖_{L²(γ)} → 0 as R → ∞
* `cutoff_gradient_extra_term` - ‖f·∇χ_R‖_{L²(γ)} → 0 as R → ∞
* `tendsto_cutoff_W12` - f^(R) → f in W^{1,2}(γ) as R → ∞

-/

open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology

namespace GaussianSobolev

variable {n : ℕ}

/-! ### L² Convergence Lemmas -/

/-- For `f ∈ L²(γ)`, the cutoff error `f - f·χ_R` tends to zero in `L²(γ)` as `R → ∞`.
Dominated convergence applies because `|f - f·χ_R|² ≤ |f|²` and `χ_R → 1` pointwise. -/
lemma cutoff_L2_convergence (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R => eLpNorm (f - f * smoothCutoffR R) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  have heq (R : ℝ) : f - f * smoothCutoffR R = fun x ↦ f x * (1 - smoothCutoffR R x) := by
    ext x
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  simp_rw [heq]
  refine tendsto_eLpNorm_zero_of_dominated (by norm_num) (by simp) hf ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hf.aestronglyMeasurable.mul
      (continuous_const.sub (smoothCutoffR_contDiff hR).continuous).aestronglyMeasurable
  · filter_upwards with R
    filter_upwards with x
    have hnonneg : 0 ≤ 1 - smoothCutoffR R x := sub_nonneg.mpr (smoothCutoffR_le_one R x)
    rw [norm_mul, Real.norm_of_nonneg hnonneg]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [smoothCutoffR_nonneg R x])
  · filter_upwards with x
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (smoothCutoffR_tendsto_one x)
    simpa only [sub_self, mul_zero] using h.const_mul (f x)

/-- If the pointwise Fréchet derivative of `f` belongs to `L²(γ)`, the gradient error
`(1 - χ_R) • fderiv ℝ f` tends to zero in `L²(γ)` as `R → ∞`. -/
lemma cutoff_gradient_error_bound (f : E n → ℝ)
    (hf_grad : MemLp (fun x => fderiv ℝ f x) 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  refine tendsto_eLpNorm_zero_of_dominated (by norm_num) (by simp) hf_grad ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (continuous_const.sub (smoothCutoffR_contDiff hR).continuous).aestronglyMeasurable.smul
      hf_grad.aestronglyMeasurable
  · filter_upwards with R
    filter_upwards with x
    have hnonneg : 0 ≤ 1 - smoothCutoffR R x := sub_nonneg.mpr (smoothCutoffR_le_one R x)
    rw [norm_smul, Real.norm_of_nonneg hnonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [smoothCutoffR_nonneg R x])
  · filter_upwards with x
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (smoothCutoffR_tendsto_one x)
    simpa only [sub_self, zero_smul] using h.smul_const (fderiv ℝ f x)

/-- For `f ∈ L²(γ)`, the extra gradient term `f • fderiv ℝ χ_R` tends to zero in
`L²(γ)` as `R → ∞`, by the uniform inverse-radius bound on the cutoff derivative. -/
lemma cutoff_gradient_extra_term (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := smoothCutoffR_fderiv_bound (n := n)
  have hdiv : Tendsto (fun R : ℝ ↦ C / R) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (nhds 0)).const_mul C
  have hofReal : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (C / R)) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  have hupper : Tendsto (fun R ↦ ENNReal.ofReal (C / R) * eLpNorm f 2 (stdGaussianE n))
      atTop (nhds 0) := by
    simpa only [zero_mul] using
      (ENNReal.Tendsto.mul_const hofReal (Or.inr hf.eLpNorm_lt_top.ne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ zero_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hCR : 0 ≤ C / R := div_nonneg hC.le hR.le
    calc
      _ ≤ eLpNorm ((C / R) • (fun x ↦ ‖f x‖)) 2 (stdGaussianE n) := by
        have hmeas : AEStronglyMeasurable
            (fun x ↦ f x • fderiv ℝ (smoothCutoffR R) x) (stdGaussianE n) :=
          hf.aestronglyMeasurable.smul (measurable_fderiv ℝ _).aestronglyMeasurable
        apply eLpNorm_mono_real hmeas
        intro x
        rw [norm_smul, Pi.smul_apply, smul_eq_mul, mul_comm ‖f x‖]
        exact mul_le_mul_of_nonneg_right (hbound R hR x) (norm_nonneg _)
      _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCR, eLpNorm_norm _ hf.aestronglyMeasurable]

/-- At a point on the sphere of positive radius `R`, a differentiable product that vanishes
on the entire closed ball has zero Fréchet derivative. The ball determines the within-derivative
uniquely, including at the boundary. -/
private lemma fderiv_zero_at_ball_boundary {R : ℝ} {f g : E n → ℝ} {x : E n}
    (hR : 0 < R) (hnorm_eq : ‖x‖ = R)
    (h_zero_ball : ∀ y, ‖y‖ ≤ R → (f * g) y = 0)
    (hdiff_prod : DifferentiableAt ℝ (f * g) x) :
    fderiv ℝ (f * g) x = 0 := by
  have h_unique : UniqueDiffOn ℝ (Metric.closedBall (0 : E n) R) :=
    uniqueDiffOn_convex (convex_closedBall 0 R)
      ((Metric.nonempty_ball.mpr hR).mono Metric.ball_subset_interior_closedBall)
  have hx : x ∈ Metric.closedBall (0 : E n) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_eq.le
  have hzero : HasFDerivWithinAt (fun _ : E n ↦ (0 : ℝ)) 0 (Metric.closedBall 0 R) x :=
    (hasFDerivAt_const (𝕜 := ℝ) 0 x).hasFDerivWithinAt
  refine (h_unique x hx).eq hdiff_prod.hasFDerivAt.hasFDerivWithinAt (hzero.congr' ?_ hx)
  intro y hy
  exact h_zero_ball y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)

/-! ### Main Cutoff Theorem -/

set_option maxHeartbeats 8000000 in
/-- For `f ∈ W^{1,2}(γ)` in the pointwise Fréchet derivative convention, the squared
Sobolev error of the cutoff `f·χ_R` tends to zero as `R → ∞`. -/
theorem tendsto_cutoff_W12 (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        GaussianSobolevNormSq n (f * smoothCutoffR R - f) (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  -- Extract hypotheses
  obtain ⟨hf_L2, hf_grad⟩ := hf

  -- GaussianSobolevNormSq = ||f||² + ||∇f||²
  simp only [GaussianSobolevNormSq]

  -- The sum of two terms both tending to 0 tends to 0
  have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
  rw [h0]
  apply Filter.Tendsto.add

  -- Part 1: ||f * χ_R - f||_2² → 0
  · -- Note: f * χ_R - f = -(f - f * χ_R), so ||f * χ_R - f||_2 = ||f - f * χ_R||_2
    have heq : ∀ R : ℝ, eLpNorm (f * smoothCutoffR R - f) 2 (stdGaussianE n)
        = eLpNorm (f - f * smoothCutoffR R) 2 (stdGaussianE n) := by
      intro R
      have h1 : (f * smoothCutoffR R - f) = -(f - f * smoothCutoffR R) := by
        ext x
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
        ring
      rw [h1]
      rw [eLpNorm_neg]
    simp_rw [heq]
    -- Now use cutoff_L2_convergence
    have hL2 := cutoff_L2_convergence f hf_L2
    -- Use ENNReal.Tendsto.pow: if a → 0, then a^n → 0^n = 0
    have hsq := ENNReal.Tendsto.pow (n := 2) hL2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    exact hsq

  -- Part 2: ||∇(f * χ_R - f)||_2² → 0
  · -- We need to bound ||∇(f * χ_R - f)|| ≤ ||(1-χ_R)∇f|| + ||f∇χ_R||

    -- Get the convergence of the two components
    have hterm1 := cutoff_gradient_error_bound f hf_grad
    have hterm2 := cutoff_gradient_extra_term f hf_L2

    -- The sum of two terms both tending to 0 tends to 0
    have hsum_tendsto : Filter.Tendsto (fun R =>
        eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n) +
        eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
      rw [h0]
      exact Filter.Tendsto.add hterm1 hterm2

    -- The eLpNorm of the gradient is bounded by this sum (by triangle inequality on fderiv)
    have hgrad_tendsto : Filter.Tendsto (fun R =>
        eLpNorm (fun x => ‖fderiv ℝ (f * smoothCutoffR R - f) x‖) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
      -- Use squeeze theorem with eventual bounds (only need R > 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto ?_ ?_
      · -- Eventually 0 ≤ LHS (always true for eLpNorm)
        filter_upwards with R
        exact zero_le
      · -- Eventually LHS ≤ RHS (only need for R > 0)
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR_pos : 0 < R)
        -- Need: ||∇(f * χ_R - f)|| ≤ ||(1-χ_R)∇f|| + ||f∇χ_R||
        have hgrad_meas : AEStronglyMeasurable
            (fderiv ℝ (f * smoothCutoffR R - f)) (stdGaussianE n) :=
          (measurable_fderiv ℝ _).aestronglyMeasurable
        rw [eLpNorm_norm _ hgrad_meas]
        have hnorm_bound : ∀ x, ‖fderiv ℝ (f * smoothCutoffR R - f) x‖ ≤
            ‖f x • fderiv ℝ (smoothCutoffR R) x‖ + ‖(1 - smoothCutoffR R x) • fderiv ℝ f x‖ := by
          intro x
          -- Now we have hR_pos : 0 < R from the filter
          by_cases hf_diff : DifferentiableAt ℝ f x
          · -- f differentiable: use product rule and triangle inequality
            have hχ_diff : DifferentiableAt ℝ (smoothCutoffR R) x :=
              (smoothCutoffR_contDiff hR_pos).differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) x
            have h1 : fderiv ℝ (f * smoothCutoffR R - f) x =
                fderiv ℝ (f * smoothCutoffR R) x - fderiv ℝ f x :=
              fderiv_sub (hf_diff.mul hχ_diff) hf_diff
            rw [h1, fderiv_mul hf_diff hχ_diff]
            have heq : f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x - fderiv ℝ f x =
                f x • fderiv ℝ (smoothCutoffR R) x - (1 - smoothCutoffR R x) • fderiv ℝ f x := by
              ext v
              simp only [sub_apply, add_apply,
                smul_apply, sub_smul, one_smul]
              ring
            rw [heq]
            exact norm_sub_le _ _
          · -- f not differentiable at x: fderiv f x = 0
            have hdf : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf_diff
            simp only [hdf, smul_zero, norm_zero, add_zero]
            -- Need: ‖fderiv (f * χ_R - f) x‖ ≤ ‖f x • fderiv χ_R x‖
            -- Case analysis on whether (f * χ_R - f) is differentiable:
            by_cases hdiff_prod : DifferentiableAt ℝ (f * smoothCutoffR R - f) x
            · -- Product differentiable but f not differentiable at x.
              have hχ_smooth := smoothCutoffR_contDiff (n := n) hR_pos
              have hχ_diff : DifferentiableAt ℝ (smoothCutoffR (n := n) R) x :=
                hχ_smooth.differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) x
              have hχ_eq_one : smoothCutoffR R x = 1 := by
                by_contra hne
                have h_nonzero : smoothCutoffR R x - 1 ≠ 0 := sub_ne_zero.mpr hne
                have heq : f * smoothCutoffR R - f = f * (smoothCutoffR R - 1) := by
                  ext y; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; ring
                have hdiff_prod' := hdiff_prod
                rw [heq] at hdiff_prod'
                have hf_diff' : DifferentiableAt ℝ f x := by
                  -- Define the functions explicitly
                  let num : E n → ℝ := fun y => f y * (smoothCutoffR R y - 1)
                  let den : E n → ℝ := fun y => smoothCutoffR R y - 1
                  have hnum : DifferentiableAt ℝ num x := by
                    have heq' : num = (f * (smoothCutoffR R - 1)) := by
                      ext y; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, num]
                    rw [heq']; exact hdiff_prod'
                  have hden : DifferentiableAt ℝ den x :=
                    hχ_diff.sub (differentiableAt_const 1)
                  have hden_ne : den x ≠ 0 := h_nonzero
                  have hden_inv : DifferentiableAt ℝ (fun y => (den y)⁻¹) x :=
                    hden.inv hden_ne
                  have h_div : DifferentiableAt ℝ (num / den) x := by
                    have heq : num / den = fun y => num y * (den y)⁻¹ := by
                      ext y; simp [div_eq_mul_inv, num, den]
                    rw [heq]
                    exact hnum.mul hden_inv
                  -- num / den = f near x (since den is continuous and nonzero at x)
                  have h_ratio_near : f =ᶠ[nhds x] (num / den) := by
                    have h_cont : ContinuousAt den x := hden.continuousAt
                    have h_nhds : ∀ᶠ y in nhds x, den y ≠ 0 :=
                      h_cont.eventually_ne hden_ne
                    filter_upwards [h_nhds] with y hy
                    simp only [Pi.div_apply, num, den]
                    exact (mul_div_cancel_right₀ (f y) hy).symm
                  exact h_div.congr_of_eventuallyEq h_ratio_near
                exact hf_diff hf_diff'
              -- χ_R(x) = 1 means ‖x‖ ≤ R. Case split on strict inequality.
              by_cases hnorm_lt : ‖x‖ < R
              · -- Case ‖x‖ < R: χ_R = 1 in a neighborhood, so f * χ_R - f = 0 locally
                have hball := Metric.ball_mem_nhds x (by linarith : 0 < R - ‖x‖)
                have h_local_zero : ∀ᶠ y in nhds x, (f * smoothCutoffR (n := n) R - f) y = 0 := by
                  filter_upwards [hball] with y hy
                  simp only [Metric.mem_ball, dist_eq_norm] at hy
                  have hy_norm : ‖y‖ < R := by
                    have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
                    linarith
                  have hχ_y : smoothCutoffR R y = 1 := smoothCutoffR_eq_one_of_norm_le hR_pos (le_of_lt hy_norm)
                  simp only [Pi.mul_apply, Pi.sub_apply, hχ_y, mul_one, sub_self]
                have hfderiv_zero : fderiv ℝ (f * smoothCutoffR R - f) x = 0 := by
                  have h_eq : (f * smoothCutoffR (n := n) R - f) =ᶠ[nhds x] (fun _ : E n => (0 : ℝ)) := by
                    filter_upwards [h_local_zero] with y hy; exact hy
                  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h_eq]
                  exact fderiv_const_apply (0 : ℝ)
                simp only [hfderiv_zero, norm_zero]
                exact norm_nonneg _
              · -- Case ‖x‖ ≥ R: Since χ_R(x) = 1, we have ‖x‖ ≤ R, so ‖x‖ = R
                push Not at hnorm_lt
                have hnorm_le : ‖x‖ ≤ R := by
                  by_contra hgt; push Not at hgt
                  -- ‖x‖ > R, so ‖x‖/R > 1
                  have hgt' : ‖x‖ / R > 1 := (one_lt_div hR_pos).mpr hgt
                  -- When ‖x‖/R > 1, smoothCutoff (‖x‖/R) < 1, contradicting χ_R(x) = 1
                  have hlt1 : smoothCutoff (‖x‖ / R) < 1 := by
                    by_cases hge2 : ‖x‖ / R ≥ 2
                    · have h0 := smoothCutoff_eq_zero_of_ge (by
                        rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hR_pos.le)]; exact hge2)
                      simp only [h0]; norm_num
                    · push Not at hge2
                      -- 1 < ‖x‖/R, so smoothCutoff < 1 by the lemma
                      have habs1 : 1 < |‖x‖ / R| := by
                        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR_pos.le)]; exact hgt'
                      exact smoothCutoff_lt_one_of_abs_gt_one habs1
                  have hχ_eq : smoothCutoff (‖x‖ / R) = 1 := hχ_eq_one
                  linarith [hlt1, hχ_eq]
                have hfderiv_prod_zero : fderiv ℝ (f * smoothCutoffR R - f) x = 0 := by
                  -- Define g = χ_R - 1 as an explicit function
                  let g : E n → ℝ := fun y => smoothCutoffR R y - 1
                  have heq' : f * smoothCutoffR R - f = f * g := by
                    ext y; simp only [Pi.mul_apply, Pi.sub_apply]; ring
                  rw [heq'] at hdiff_prod ⊢
                  have hnorm_eq : ‖x‖ = R := le_antisymm hnorm_le hnorm_lt
                  -- The function is 0 on the closed ball (not just interior)
                  have h_zero_ball : ∀ y, ‖y‖ ≤ R → (f * g) y = 0 := by
                    intro y hy
                    simp only [Pi.mul_apply]
                    have : smoothCutoffR R y = 1 := smoothCutoffR_eq_one_of_norm_le hR_pos hy
                    simp only [g, this, sub_self, mul_zero]
                  -- Apply the helper lemma for fderiv at ball boundary
                  exact fderiv_zero_at_ball_boundary hR_pos hnorm_eq h_zero_ball hdiff_prod
                simp only [hfderiv_prod_zero, norm_zero]
                exact norm_nonneg _
            · have h0 : fderiv ℝ (f * smoothCutoffR R - f) x = 0 :=
                fderiv_zero_of_not_differentiableAt hdiff_prod
              simp only [h0, norm_zero]
              exact norm_nonneg _
        -- Lift pointwise bound to eLpNorm bound via triangle inequality
        -- Pre-compute continuity for fderiv of cutoff to avoid repeated elaboration
        have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
        have hcont_fderiv : Continuous (fun x : E n => fderiv ℝ (smoothCutoffR (n := n) R) x) :=
          (smoothCutoffR_contDiff (n := n) hR_pos).continuous_fderiv hne
        have hcont_cutoff : Continuous (smoothCutoffR (n := n) R) :=
          (smoothCutoffR_contDiff (n := n) hR_pos).continuous
        -- Define intermediate terms to avoid repeated elaboration
        let term1 := fun x : E n => (1 - smoothCutoffR R x) • fderiv ℝ f x
        let term2 := fun x : E n => f x • fderiv ℝ (smoothCutoffR R) x
        -- Step 1: Use pointwise bound
        have hstep1 : eLpNorm (fun x => fderiv ℝ (f * smoothCutoffR R - f) x) 2 (stdGaussianE n)
            ≤ eLpNorm (fun x => ‖term2 x‖ + ‖term1 x‖) 2 (stdGaussianE n) := by
          exact eLpNorm_mono_real hgrad_meas hnorm_bound
        -- Apply the seminorm triangle inequality to the two norm functions.
        have hmeas1 : AEStronglyMeasurable term2 (stdGaussianE n) :=
          hf_L2.aestronglyMeasurable.smul hcont_fderiv.aestronglyMeasurable
        have hmeas2 : AEStronglyMeasurable term1 (stdGaussianE n) :=
          ((continuous_const.sub hcont_cutoff).aestronglyMeasurable).smul hf_grad.aestronglyMeasurable
        refine hstep1.trans ?_
        change eLpNorm ((fun x => ‖term2 x‖) + (fun x => ‖term1 x‖)) 2 (stdGaussianE n) ≤
          eLpNorm term1 2 (stdGaussianE n) + eLpNorm term2 2 (stdGaussianE n)
        rw [add_comm (eLpNorm term1 2 (stdGaussianE n)) (eLpNorm term2 2 (stdGaussianE n))]
        simpa only [eLpNorm_norm _ hmeas1, eLpNorm_norm _ hmeas2] using
          eLpNorm_add_le (μ := stdGaussianE n)
            (f := fun x ↦ ‖term2 x‖) (g := fun x ↦ ‖term1 x‖)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)

    -- Then square the limit using ENNReal.Tendsto.pow
    have hsq := ENNReal.Tendsto.pow (n := 2) hgrad_tendsto
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
    exact hsq

end GaussianSobolev
