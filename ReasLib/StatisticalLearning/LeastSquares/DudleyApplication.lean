/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib
import ReasLib.StatisticalLearning.LeastSquares.Defs
import ReasLib.StatisticalLearning.LeastSquares.Localization
import ReasLib.StatisticalLearning.LeastSquares.SubGaussianity
import ReasLib.StatisticalLearning.Dudley
import ReasLib.StatisticalLearning.MetricEntropy
import ReasLib.StatisticalLearning.GaussianMeasure

/-!
# Dudley's entropy bound for empirical processes

Dudley's chaining bound controls the expected signed Gaussian supremum on the empirical
image of a function class. For a localized star-shaped class, Gaussian negation symmetry
gives a bound for the expected absolute supremum with twice the constant.
-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure

namespace LeastSquares

variable {X : Type*}

/-- For positive sample size, the expected signed supremum of the Gaussian empirical
process on `G` is bounded by `(12√2)/√n` times the entropy integral of its empirical
image with upper limit `D`, where `D > 0`. The image is totally bounded with diameter at
most `D`, the integral is finite, the paths on the image are continuous, and some member
of `G` vanishes on the sample. -/
lemma dudley_empiricalProcess (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (G : Set (X → ℝ))
    (hG_tb : TotallyBounded (empiricalMetricImage n x '' G))
    (D : ℝ) (hD : 0 < D)
    (hdiam : Metric.diam (empiricalMetricImage n x '' G) ≤ D)
    -- Base point hypotheses
    (g₀ : X → ℝ) (hg₀ : g₀ ∈ G) (hcenter : ∀ i, g₀ (x i) = 0)
    -- Entropy finiteness
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' G) D ≠ ⊤)
    -- Continuity in index
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' G)) =>
      innerProductProcess n v.1 w)) :
    ∫ w, ⨆ g ∈ G, empiricalProcess n x g w ∂(stdGaussianPi n) ≤
    (12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral (empiricalMetricImage n x '' G) D := by
  let Gx := empiricalMetricImage n x '' G
  let v₀ := empiricalMetricImage n x g₀
  have hσ : 0 < subGaussianParam n :=
    div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hv₀_mem : v₀ ∈ Gx := ⟨g₀, hg₀, rfl⟩
  have hv₀_zero : v₀ = 0 := by
    funext i
    exact hcenter i
  have hv₀_center : ∀ w, innerProductProcess n v₀ w = 0 := by
    intro w
    rw [hv₀_zero]
    change (n : ℝ)⁻¹ * (∑ i : Fin n, w i * 0) = 0
    simp
  have h_sup_eq (w : Fin n → ℝ) : (⨆ g ∈ G, empiricalProcess n x g w) =
      ⨆ v ∈ Gx, innerProductProcess n v w := by
    simp_rw [empiricalProcess_eq_innerProductProcess]
    have h_bdd : BddAbove
        (Set.range fun g : G => innerProductProcess n (empiricalMetricImage n x g.1) w) := by
      refine ⟨empiricalNorm n w * D, ?_⟩
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      have h_mem : empiricalMetricImage n x g ∈ Gx := ⟨g, hg, rfl⟩
      have h_norm_le : empiricalNorm n (empiricalMetricImage n x g) ≤ D := by
        have h_dist_zero : dist (empiricalMetricImage n x g) (0 : EmpiricalSpace n) =
            empiricalNorm n (empiricalMetricImage n x g) := by
          change empiricalNorm n (fun i => g (x i) - 0) = empiricalNorm n (fun i => g (x i))
          simp only [sub_zero]
        rw [← h_dist_zero, ← hv₀_zero]
        exact (Metric.dist_le_diam_of_mem hG_tb.isBounded h_mem hv₀_mem).trans hdiam
      exact (le_abs_self _).trans <|
        (abs_innerProductProcess_le n (empiricalMetricImage n x g) w).trans <|
          mul_le_mul_of_nonneg_left h_norm_le (empiricalNorm_nonneg n w)
    have h_ssup : sSup ∅ ≤ ⨆ (g : G), innerProductProcess n (empiricalMetricImage n x g.1) w := by
      rw [Real.sSup_empty, ← hv₀_center w]
      exact le_ciSup h_bdd (⟨g₀, hg₀⟩ : G)
    exact (ciSup_image (s := G) (f := empiricalMetricImage n x)
      (g := fun v => innerProductProcess n v w) h_bdd h_ssup).symm
  conv_lhs =>
    arg 2
    ext w
    rw [h_sup_eq w]
  exact dudley (μ := stdGaussianPi n) hσ (innerProductProcess_isSubGaussianProcess n hn)
    hG_tb hD hdiam v₀ hv₀_mem hv₀_center (innerProductProcess_measurable n)
    (innerProductProcess_exp_integrable n) hfinite hcont

/-- For positive sample size and radius `δ`, the local Gaussian complexity of a
star-shaped class is bounded by `(24√2)/√n` times the entropy integral of the localized
empirical image up to `2δ`. The image is totally bounded, the integral is finite, the
paths are continuous there, and the suprema for both signs are integrable. -/
lemma local_gaussian_complexity_bound (n : ℕ) (hn : 0 < n) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X)
    (hH_star : IsStarShaped H)
    -- Hypotheses for Dudley application
    (hH_tb : TotallyBounded (empiricalMetricImage n x '' localizedBall H δ x))
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) ≠ ⊤)
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' localizedBall H δ x)) =>
      innerProductProcess n v.1 w))
    -- Integrability hypotheses for the |Z| ≤ 2·sup Z bound
    (hint_pos : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w)
      (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w)
      (stdGaussianPi n)) :
    LocalGaussianComplexity n H δ x ≤
    (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) := by
  let G := localizedBall H δ x
  let Gx := empiricalMetricImage n x '' G
  let μ := stdGaussianPi n
  have hG_star : IsStarShaped G := localizedBall_isStarShaped n H δ (le_of_lt hδ) x hH_star
  have h0_G : (0 : X → ℝ) ∈ G := hG_star.1
  have hD : 0 < 2 * δ := by linarith
  have hdiam : Metric.diam Gx ≤ 2 * δ := localizedBall_diam n H δ (le_of_lt hδ) x
  have h0_center : ∀ i, (0 : X → ℝ) (x i) = 0 := fun _ => rfl
  unfold LocalGaussianComplexity
  have h_abs_bound := integral_abs_sup_le_two_mul_integral_sup_of_starShaped n G x hG_star hint_pos hint_neg
  have h_dudley := dudley_empiricalProcess n hn x G hH_tb (2*δ) hD hdiam
    (0 : X → ℝ) h0_G h0_center hfinite hcont
  calc ∫ w, ⨆ h ∈ G, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂μ
      = ∫ w, ⨆ h ∈ G, |empiricalProcess n x h w| ∂μ := by congr 1
    _ ≤ 2 * ∫ w, ⨆ h ∈ G, empiricalProcess n x h w ∂μ := h_abs_bound
    _ ≤ 2 * ((12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral Gx (2*δ)) := by
        apply mul_le_mul_of_nonneg_left h_dudley (by norm_num : (0 : ℝ) ≤ 2)
    _ = (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral Gx (2*δ) := by ring

end LeastSquares

