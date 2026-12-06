/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Basic
import ReasLib.Analysis.Calculus.ContDiff.SupportBounds

/-!
# Scalar and radial smooth cutoffs

The scalar cutoff equals one on the closed unit interval and vanishes where the absolute
value is at least two. Rescaling by absolute value on the real line or by the Euclidean norm
gives a compactly supported smooth cutoff at each positive radius.
-/

@[expose] public section

open Filter Topology
open scoped Topology

namespace GaussianSobolev

variable {n : ℕ}

/-- Standard smooth cutoff function: χ(x) = 1 for |x| ≤ 1, χ(x) = 0 for |x| ≥ 2. -/
noncomputable def smoothCutoff : ℝ → ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun 2

/-- The scalar cutoff is the smooth transition evaluated at `2 - |x|`. -/
lemma smoothCutoff_eq_smoothTransition (x : ℝ) :
    smoothCutoff x = Real.smoothTransition (2 - |x|) := by
  have hden : (2 : ℝ) - 1 = 1 := by norm_num
  simp [smoothCutoff, ContDiffBumpBase.ofInnerProductSpace, Real.norm_eq_abs, hden]

/-- The scalar cutoff is infinitely differentiable on the real line. -/
lemma smoothCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hmem : ((2 : ℝ), x) ∈ (Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    refine ⟨?_, by simp⟩
    norm_num
  have hnhds : (Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 ((2 : ℝ), x) := by
    have hopen : IsOpen (Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      IsOpen.prod isOpen_Ioi isOpen_univ
    exact hopen.mem_nhds hmem
  have h_at :
      ContDiffAt ℝ (⊤ : ℕ∞)
        (Function.uncurry (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun) ((2 : ℝ), x) :=
    (ContDiffBumpBase.ofInnerProductSpace ℝ).smooth.contDiffAt hnhds
  have h_comp : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => ((2 : ℝ), y)) x :=
    (contDiffAt_const (c := (2 : ℝ))).prodMk contDiffAt_id
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fun y : ℝ => Function.uncurry (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun ((2 : ℝ), y)) x
  exact h_at.comp x h_comp

/-- The scalar cutoff equals one on the closed unit interval `[-1, 1]`. -/
lemma smoothCutoff_eq_one_of_le {x : ℝ} (hx : |x| ≤ 1) : smoothCutoff x = 1 := by
  have h : (1 : ℝ) ≤ 2 - |x| := by linarith
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.one_of_one_le (x := 2 - |x|) h)

/-- The scalar cutoff vanishes wherever the absolute value is at least two. -/
lemma smoothCutoff_eq_zero_of_ge {x : ℝ} (hx : 2 ≤ |x|) : smoothCutoff x = 0 := by
  have h : 2 - |x| ≤ 0 := by linarith
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.zero_of_nonpos (x := 2 - |x|) h)

/-- The scalar cutoff is everywhere nonnegative. -/
lemma smoothCutoff_nonneg (x : ℝ) : 0 ≤ smoothCutoff x := by
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.nonneg (x := 2 - |x|))

/-- The scalar cutoff is everywhere bounded above by one. -/
lemma smoothCutoff_le_one (x : ℝ) : smoothCutoff x ≤ 1 := by
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.le_one (x := 2 - |x|))

/-- The scalar cutoff equals one exactly on `[-1, 1]`. -/
lemma smoothCutoff_eq_one_iff_abs_le {x : ℝ} : smoothCutoff x = 1 ↔ |x| ≤ 1 := by
  have h' : (1 : ℝ) ≤ 2 - |x| ↔ |x| ≤ 1 := by
    constructor
    · intro h
      linarith
    · intro h
      have h' : 1 + |x| ≤ 2 := by linarith
      exact (le_sub_iff_add_le).2 h'
  simp [smoothCutoff_eq_smoothTransition, h']

/-- The smooth cutoff is strictly less than 1 for |x| > 1.

    Proof strategy:
    - If 1 < |x|, then 2 - |x| < 1
    - `Real.smoothTransition` is strictly less than 1 on inputs < 1 -/
lemma smoothCutoff_lt_one_of_abs_gt_one {x : ℝ} (hx1 : 1 < |x|) :
    smoothCutoff x < 1 := by
  have hlt : 2 - |x| < 1 := by linarith
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.lt_one_of_lt_one (x := 2 - |x|) hlt)

/-- The function support of the scalar cutoff is contained in `[-2, 2]`. -/
lemma smoothCutoff_support : Function.support smoothCutoff ⊆ Set.Icc (-2) 2 := by
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra h
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  cases h with
  | inl h =>
    have : 2 ≤ |x| := by simp [abs_of_neg (lt_trans h (neg_lt_zero.mpr two_pos))]; linarith
    exact hx (smoothCutoff_eq_zero_of_ge this)
  | inr h =>
    have : 2 ≤ |x| := by simp [abs_of_pos (lt_trans two_pos h)]; linarith
    exact hx (smoothCutoff_eq_zero_of_ge this)

/-- Rescaled smooth cutoff: χ_R(x) = χ(‖x‖/R) where χ is the standard cutoff -/
noncomputable def smoothCutoffR (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smoothCutoff (‖x‖ / R)

/-- For positive radius `R`, the radial cutoff equals one on the closed ball of radius `R`. -/
lemma smoothCutoffR_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) : smoothCutoffR R x = 1 := by
  unfold smoothCutoffR
  apply smoothCutoff_eq_one_of_le
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
  exact div_le_one_of_le₀ hx hR.le

/-- For positive radius `R`, the radial cutoff vanishes wherever the norm is at least `2 * R`. -/
lemma smoothCutoffR_eq_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : 2 * R ≤ ‖x‖) : smoothCutoffR R x = 0 := by
  unfold smoothCutoffR
  apply smoothCutoff_eq_zero_of_ge
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
  calc 2 = 2 * R / R := by field_simp
    _ ≤ ‖x‖ / R := div_le_div_of_nonneg_right hx hR.le

/-- The radial cutoff is nonnegative for every real radius. -/
lemma smoothCutoffR_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ smoothCutoffR R x :=
  smoothCutoff_nonneg _

/-- The radial cutoff is bounded above by one for every real radius. -/
lemma smoothCutoffR_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : smoothCutoffR R x ≤ 1 :=
  smoothCutoff_le_one _

/-- The radial cutoff at positive radius is infinitely differentiable. -/
lemma smoothCutoffR_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffR R : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < R
  · -- Case: ‖x‖ < R, so smoothCutoffR R is locally constant = 1
    have h_eq : ∀ᶠ y in nhds x, smoothCutoffR R y = 1 := by
      have hmem : Metric.ball x (R - ‖x‖) ∈ nhds x := Metric.ball_mem_nhds x (by linarith)
      filter_upwards [hmem] with y hy
      apply smoothCutoffR_eq_one_of_norm_le hR
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
      linarith
    have h_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) x := contDiffAt_const
    apply h_const.congr_of_eventuallyEq
    filter_upwards [h_eq] with y hy
    simp [hy]
  · -- Case: ‖x‖ ≥ R, so x ≠ 0 and norm is smooth at x (EuclideanSpace has InnerProductSpace)
    push Not at hx
    have hx_ne : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      linarith
    unfold smoothCutoffR
    -- Compose: smoothCutoff ∘ (· / R) ∘ norm
    -- norm is smooth at x ≠ 0 for InnerProductSpace
    have h_norm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) x := contDiffAt_norm ℝ hx_ne
    have h_div : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / R) := contDiff_id.div_const R
    have h_comp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ / R) x :=
      h_div.contDiffAt.comp x h_norm
    exact smoothCutoff_contDiff.contDiffAt.comp x h_comp1

/-- The smooth scalar cutoff has a globally bounded derivative because it has compact support. -/
private lemma smoothCutoff_deriv_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖deriv smoothCutoff x‖ ≤ C := by
  have hcompact : HasCompactSupport smoothCutoff := by
    rw [hasCompactSupport_def]
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      ((closure_mono smoothCutoff_support).trans_eq isClosed_Icc.closure_eq)
  obtain ⟨C, hC, hbound⟩ :=
    hcompact.exists_norm_fderiv_le (smoothCutoff_contDiff.of_le (by simp))
  refine ⟨C + 1, by linarith, fun x ↦ ?_⟩
  exact (norm_deriv_eq_norm_fderiv.trans_le (hbound x)).trans (by linarith)

/-- Scaling the norm by the reciprocal of a positive radius gives a function whose Fréchet
derivative has operator norm at most that reciprocal, by the Lipschitz bound. -/
private lemma fderiv_norm_div_bound {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / R) x‖ ≤ 1 / R := by
  have hLip :
      LipschitzWith ⟨1 / R, by positivity⟩ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / R) :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      have hnorm : dist ‖y‖ ‖z‖ ≤ dist y z := by
        simpa using (lipschitzWith_one_norm.dist_le_mul y z)
      change dist (‖y‖ / R) (‖z‖ / R) ≤ (1 / R) * dist y z
      rw [Real.dist_eq] at hnorm ⊢
      rw [← sub_div, abs_div, abs_of_pos hR, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hnorm hR.le
  exact norm_fderiv_le_of_lipschitz ℝ hLip

/-- The operator norm of the radial cutoff derivative is bounded by `C / R`, uniformly in
the point and the positive radius `R`. The cutoff is locally constant inside the radius,
and outside that region the chain rule combines the scalar bound with the scaled norm bound. -/
lemma smoothCutoffR_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (smoothCutoffR R) x‖ ≤ C / R := by
  obtain ⟨C, hC, hbound⟩ := smoothCutoff_deriv_bounded
  refine ⟨C, hC, fun R hR x ↦ ?_⟩
  by_cases hx : ‖x‖ < R
  · have heq : smoothCutoffR R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact smoothCutoffR_eq_one_of_norm_le hR (by linarith [norm_le_insert' y x])
    rw [heq.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
    exact div_nonneg hC.le hR.le
  · have hx_ne : x ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hR)
    have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffAt_norm ℝ hx_ne).differentiableAt (n := 1) (by simp)
    have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / R) x := by
      simpa only [div_eq_mul_inv] using hnorm_diff.mul_const R⁻¹
    have hscalar : DifferentiableAt ℝ smoothCutoff (‖x‖ / R) :=
      smoothCutoff_contDiff.differentiable (by simp) _
    have hscalar_bound : ‖fderiv ℝ smoothCutoff (‖x‖ / R)‖ ≤ C := by
      rw [← norm_deriv_eq_norm_fderiv]
      exact hbound (‖x‖ / R)
    change ‖fderiv ℝ (smoothCutoff ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / R) x‖ ≤ C / R
    rw [fderiv_comp x hscalar hnorm]
    calc
      _ ≤ ‖fderiv ℝ smoothCutoff (‖x‖ / R)‖ *
          ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / R) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (1 / R) :=
        mul_le_mul hscalar_bound (fderiv_norm_div_bound hR x) (norm_nonneg _) hC.le
      _ = C / R := by ring

/-- At positive radius `R`, the function support of the radial cutoff lies in the closed ball
of radius `2 * R`. -/
lemma smoothCutoffR_support_subset {R : ℝ} (hR : 0 < R) :
    Function.support (smoothCutoffR R : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.closedBall 0 (2 * R) := by
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have : smoothCutoffR R x = 0 := smoothCutoffR_eq_zero_of_norm_ge hR h.le
  simp only [Function.mem_support, this, ne_eq, not_true_eq_false] at hx

/-- At positive radius `R`, the radial cutoff has compact topological support in the closed ball
of radius `2 * R`. -/
lemma smoothCutoffR_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffR R : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * R)) isClosed_closure
  calc closure (Function.support (smoothCutoffR R))
      ⊆ closure (Metric.closedBall 0 (2 * R)) := closure_mono (smoothCutoffR_support_subset hR)
    _ = Metric.closedBall 0 (2 * R) := IsClosed.closure_eq Metric.isClosed_closedBall

/-- For any fixed x, smoothCutoffR R x → 1 as R → ∞.
    Proof: For R > ‖x‖, we have ‖x‖/R < 1, so smoothCutoff(‖x‖/R) = 1. -/
lemma smoothCutoffR_tendsto_one (x : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun R => smoothCutoffR R x) Filter.atTop (nhds 1) := by
  -- For R > ‖x‖ + 1, smoothCutoffR R x = 1 (eventually constant)
  apply tendsto_atTop_of_eventually_const (i₀ := ‖x‖ + 1)
  intro R hR
  have hR_pos : 0 < R := by
    calc 0 < ‖x‖ + 1 := by positivity
      _ ≤ R := hR
  have hxR : ‖x‖ < R := by linarith
  exact smoothCutoffR_eq_one_of_norm_le hR_pos (le_of_lt hxR)

end GaussianSobolev

namespace GaussianSobolevReal

/-- The real cutoff at radius `R` evaluates the scalar cutoff at `|x| / R`. -/
noncomputable def smoothCutoffRReal (R : ℝ) (x : ℝ) : ℝ :=
  GaussianSobolev.smoothCutoff (|x| / R)

/-- At positive radius `R`, the real cutoff equals one on the closed interval `[-R, R]`. -/
lemma smoothCutoffRReal_eq_one_of_abs_le {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : |x| ≤ R) : smoothCutoffRReal R x = 1 := by
  unfold smoothCutoffRReal
  apply GaussianSobolev.smoothCutoff_eq_one_of_le
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hR.le)]
  exact div_le_one_of_le₀ hx hR.le

/-- At positive radius `R`, the real cutoff vanishes wherever `|x| ≥ 2 * R`. -/
lemma smoothCutoffRReal_eq_zero_of_abs_ge {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : 2 * R ≤ |x|) : smoothCutoffRReal R x = 0 := by
  unfold smoothCutoffRReal
  apply GaussianSobolev.smoothCutoff_eq_zero_of_ge
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hR.le)]
  calc 2 = 2 * R / R := by field_simp
    _ ≤ |x| / R := div_le_div_of_nonneg_right hx hR.le

/-- The real cutoff is nonnegative at every point for every real radius. -/
lemma smoothCutoffRReal_nonneg (R : ℝ) (x : ℝ) : 0 ≤ smoothCutoffRReal R x :=
  GaussianSobolev.smoothCutoff_nonneg _

/-- The real cutoff is at most one at every point for every real radius. -/
lemma smoothCutoffRReal_le_one (R : ℝ) (x : ℝ) : smoothCutoffRReal R x ≤ 1 :=
  GaussianSobolev.smoothCutoff_le_one _

/-- At positive radius, the real cutoff is infinitely differentiable. -/
lemma smoothCutoffRReal_contDiff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffRReal R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < R
  · -- Case: |x| < R, so smoothCutoffRReal R is locally constant = 1
    have h_eq : ∀ᶠ y in nhds x, smoothCutoffRReal R y = 1 := by
      have hmem : Metric.ball x (R - |x|) ∈ nhds x := Metric.ball_mem_nhds x (by linarith)
      filter_upwards [hmem] with y hy
      apply smoothCutoffRReal_eq_one_of_abs_le hR
      rw [Metric.mem_ball, Real.dist_eq] at hy
      -- |y| ≤ |x| + |y - x| < |x| + (R - |x|) = R
      have h1 : |y| ≤ |x| + |y - x| := by
        calc |y| = |y - x + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ = |x| + |y - x| := add_comm _ _
      linarith
    have h_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)) x := contDiffAt_const
    apply h_const.congr_of_eventuallyEq
    filter_upwards [h_eq] with y hy
    simp [hy]
  · -- Case: |x| ≥ R, so x ≠ 0 and |·| is smooth at x
    push Not at hx
    have hx_ne : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    unfold smoothCutoffRReal
    -- Compose: smoothCutoff ∘ (· / R) ∘ |·|
    -- |·| is smooth at x ≠ 0
    have h_abs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => |y|) x := by
      rcases abs_cases x with ⟨habs, hpos⟩ | ⟨habs, hneg⟩
      · -- x ≥ 0, so x > 0 (since x ≠ 0), and |·| = id locally
        have hpos' : 0 < x := lt_of_le_of_ne hpos (Ne.symm hx_ne)
        have h_eq : ∀ᶠ y in nhds x, |y| = y := by
          filter_upwards [Ioi_mem_nhds hpos'] with y hy
          exact abs_of_pos hy
        exact contDiffAt_id.congr_of_eventuallyEq h_eq
      · -- x < 0, so |·| = -id locally
        have hneg' : x < 0 := hneg
        have h_eq : ∀ᶠ y in nhds x, |y| = -y := by
          filter_upwards [Iio_mem_nhds hneg'] with y hy
          exact abs_of_neg hy
        exact contDiff_neg.contDiffAt.congr_of_eventuallyEq h_eq
    have h_div : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / R) := contDiff_id.div_const R
    have h_comp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => |y| / R) x :=
      h_div.contDiffAt.comp x h_abs
    exact GaussianSobolev.smoothCutoff_contDiff.contDiffAt.comp x h_comp1

/-- At positive radius `R`, the real cutoff has compact topological support
contained in `[-2 * R, 2 * R]`. -/
lemma smoothCutoffRReal_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffRReal R) := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -2*R) (b := 2*R)) isClosed_closure
  calc closure (Function.support (smoothCutoffRReal R))
      ⊆ closure (Set.Icc (-2*R) (2*R)) := by
        apply closure_mono
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        simp only [Set.mem_Icc]
        constructor
        · by_contra hlt
          push Not at hlt
          have habs : 2 * R ≤ |x| := by rw [abs_of_neg (by linarith : x < 0)]; linarith
          exact hx (smoothCutoffRReal_eq_zero_of_abs_ge hR habs)
        · by_contra hgt
          push Not at hgt
          have habs : 2 * R ≤ |x| := by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; linarith
          exact hx (smoothCutoffRReal_eq_zero_of_abs_ge hR habs)
    _ = Set.Icc (-2*R) (2*R) := IsClosed.closure_eq isClosed_Icc

end GaussianSobolevReal
