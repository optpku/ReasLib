/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.SpecialFunctions.SmoothAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

section Radial

open scoped ContDiff NNReal

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth profile constant on a right neighborhood of zero defines a
smooth radial map, including at its center. -/
theorem ContDiff.comp_norm_sub_of_constant {n : WithTop ℕ∞} {f : ℝ → F}
    (hf : ContDiff ℝ n f) (c : H) {r : ℝ} (hr : 0 < r) {v : F}
    (h : ∀ t, 0 ≤ t → t < r → f t = v) :
    ContDiff ℝ n (fun x => f ‖x - c‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = c
  · subst x
    have hc : ContDiffAt ℝ n (fun _ : H => v) c := contDiffAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds c hr] with y hy
    exact h _ (norm_nonneg _) (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  · have hg : ContDiffAt ℝ n (fun y : H => ‖y - c‖) x :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
        (contDiffAt_id.sub contDiffAt_const)
    exact hf.contDiffAt.comp x hg

omit [InnerProductSpace ℝ H] [NormedSpace ℝ F] in
/-- An inward distance profile preserves the Lipschitz constant. -/
theorem LipschitzWith.comp_const_sub_norm {K : ℝ≥0} {f : ℝ → F}
    (hf : LipschitzWith K f) (c : H) (R : ℝ) :
    LipschitzWith K (fun x => f (R - ‖x - c‖)) := by
  refine LipschitzWith.of_dist_le_mul fun x y =>
    (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, dist_eq_norm]
  simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)

/-- A smooth cutoff on any pair of concentric balls with derivative bound
arbitrarily close to the reciprocal of the gap. The support lies strictly
inside the outer ball. -/
theorem SmoothCutoff.exists_contDiff_on_concentric_balls (c : H)
    {r R δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hgap : δ < R - r) :
    ∃ η : H → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall c r, η x = 1) ∧ tsupport η ⊆ Metric.ball c R ∧
      LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ η := by
  let ε := (R - r - δ) / 4
  let b := r + δ + 2 * ε
  have he : 0 < ε := by dsimp [ε]; linarith
  have hb : b < R := by dsimp [b, ε]; linarith
  let f (t : ℝ) := Real.smoothClippedRamp ε δ (b - t)
  have hf : ContDiff ℝ ∞ f :=
    (Real.smoothClippedRamp.contDiff ε δ).comp (contDiff_const.sub contDiff_id)
  have h1 (t : ℝ) (ht : t ≤ r) : f t = 1 :=
    Real.smoothClippedRamp.one_of_le he hδ (by dsimp [b]; linarith)
  refine ⟨fun x => f ‖x - c‖, hf.comp_norm_sub_of_constant c hr (v := 1)
    (fun t _ ht => h1 t ht.le), fun x => Real.smoothClippedRamp.mem_Icc ε hδ _,
    fun x hx => h1 _ (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx),
    ?_, (Real.smoothClippedRamp.lipschitzWith he hδ).comp_const_sub_norm c b⟩
  refine Set.Subset.trans (closure_minimal ?_ Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball hb)
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact le_of_not_gt fun h => hx
    (Real.smoothClippedRamp.zero_of_nonpos he hδ (sub_nonpos.mpr h.le))

/-- A property independent of the cutoff and a continuous bound at the limiting
gradient constant, proved simultaneously with one family of smooth cutoffs. -/
theorem SmoothCutoff.and_le_of_forall_contDiff_on_concentric_balls (c : H)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {P : Prop} {a : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g (R - r)⁻¹)
    (h : ∀ η : H → ℝ, ∀ C : ℝ, ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) →
      (∀ x ∈ Metric.ball c r, η x = 1) → (∀ x, |η x| ≤ 1) → 0 ≤ C →
      (∀ x, ‖fderiv ℝ η x‖ ≤ C) → tsupport η ⊆ Metric.ball c R → P ∧ a ≤ g C) :
    P ∧ a ≤ g (R - r)⁻¹ := by
  have hp := sub_pos.mpr hrR
  have ht : Tendsto (fun δ : ℝ => g δ⁻¹) (𝓝[<] (R - r)) (𝓝 (g (R - r)⁻¹)) :=
    hg.tendsto.comp ((tendsto_inv₀ hp.ne').mono_left nhdsWithin_le_nhds)
  have hb : ∀ᶠ δ in 𝓝[<] (R - r), P ∧ a ≤ g δ⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hp] with δ hδ
    obtain ⟨η, hs, he, h1, hc, hl⟩ :=
      SmoothCutoff.exists_contDiff_on_concentric_balls c hr hδ.1 hδ.2
    exact h η δ⁻¹ hs (fun x => (he x).1) (fun x hx => h1 x (Metric.ball_subset_closedBall hx))
      (fun x => by rw [abs_of_nonneg (he x).1]; exact (he x).2) (inv_nonneg.mpr hδ.1.le)
      (fun x => norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hl) hc
  exact ⟨hb.exists.choose_spec.1, ge_of_tendsto ht (hb.mono fun _ he => he.2)⟩

/-- Pass a bound obtained with smooth cutoffs to the reciprocal of the
radius gap, without a loss in the derivative constant. -/
theorem SmoothCutoff.le_of_forall_contDiff_on_concentric_balls (c : H)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {a : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g (R - r)⁻¹)
    (h : ∀ η : H → ℝ, ∀ C : ℝ, ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) →
      (∀ x ∈ Metric.ball c r, η x = 1) → (∀ x, |η x| ≤ 1) → 0 ≤ C →
      (∀ x, ‖fderiv ℝ η x‖ ≤ C) → tsupport η ⊆ Metric.ball c R → a ≤ g C) :
    a ≤ g (R - r)⁻¹ := by
  exact (SmoothCutoff.and_le_of_forall_contDiff_on_concentric_balls c hr hrR
    (P := True) hg (fun η C hs hn h1 hb hp hd ht => ⟨trivial, h η C hs hn h1 hb hp hd ht⟩)).2

end Radial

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
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (2 - t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  simp_rw [show smoothCutoff = (fun t => Real.smoothTransition (2 - |t|)) from
    funext smoothCutoff_eq_smoothTransition]
  simpa only [sub_zero, Real.norm_eq_abs] using!
    h.comp_norm_sub_of_constant (0 : ℝ) zero_lt_one (v := 1)
      (fun t _ ht => Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - t))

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

theorem contDiff_smoothCutoff_norm_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : H => smoothCutoff (‖x‖ / R)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => smoothCutoff (t / R)) :=
    smoothCutoff_contDiff.comp (contDiff_id.div_const R)
  simpa only [sub_zero] using h.comp_norm_sub_of_constant (0 : H) hR (v := 1)
    (fun t ht ht' => smoothCutoff_eq_one_of_le
      (by rw [abs_of_nonneg (div_nonneg ht hR.le)]; exact (div_le_one hR).mpr ht'.le))

/-- The radial cutoff at positive radius is infinitely differentiable. -/
lemma smoothCutoffR_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffR R : EuclideanSpace ℝ (Fin n) → ℝ) := by
  exact contDiff_smoothCutoff_norm_div hR

/-- The same explicit Lipschitz constant works in every dimension. -/
lemma smoothCutoffR_lipschitzWith {R : ℝ} (hR : 0 < R) :
    LipschitzWith (2 * ⟨R⁻¹, inv_nonneg.mpr hR.le⟩)
      (smoothCutoffR R : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hl : LipschitzWith 2 smoothCutoff := by
    have h := Real.smoothTransition.lipschitzWith.comp_const_sub_norm (0 : ℝ) 2
    simpa only [sub_zero, Real.norm_eq_abs, ← smoothCutoff_eq_smoothTransition] using h
  refine hl.comp (g := fun x => ‖x‖ / R) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (‖x‖ / R) (‖y‖ / R) ≤ R⁻¹ * dist x y
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, inv_mul_eq_div, dist_eq_norm]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hR.le

lemma smoothCutoffR_norm_fderiv_le {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (smoothCutoffR R) x‖ ≤ 2 / R := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_mk, div_eq_mul_inv] using!
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (smoothCutoffR_lipschitzWith hR)

lemma smoothCutoffR_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (smoothCutoffR R) x‖ ≤ C / R := by
  exact ⟨2, by norm_num, fun _ hR => smoothCutoffR_norm_fderiv_le hR⟩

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
  simpa only [smoothCutoffRReal, Real.norm_eq_abs] using!
    (GaussianSobolev.contDiff_smoothCutoff_norm_div (H := ℝ) hR)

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
