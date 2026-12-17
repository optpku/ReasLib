/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Error of the linearised exact penalty model along trial segments -/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace TrustRegion

section SegmentBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x d : E} {S : Set E} {L : ℝ}

/-- The derivative need only be bounded along the trial segment. -/
theorem segment_bound {f : E → F} (hs : segment ℝ x (x + d) ⊆ S)
    (hd : ∀ y ∈ S, DifferentiableAt ℝ f y)
    (hl : ∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ L) :
    ‖f (x + d) - f x‖ ≤ L * ‖d‖ := by
  simpa only [add_sub_cancel_left] using
    (convex_segment x (x + d)).norm_image_sub_le_of_norm_fderiv_le
      (fun y h => hd y (hs h)) (fun y h => hl y (hs h))
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)

/-- Second-order bound with a recorded derivative field. -/
theorem linearization_error {f : E → F} {J : E → E →L[ℝ] F}
    (hs : segment ℝ x (x + d) ⊆ S)
    (hf : ∀ y ∈ S, HasFDerivAt f (J y) y)
    (hl : 0 ≤ L) (hJ : ∀ y ∈ S, DifferentiableAt ℝ J y)
    (hbound : ∀ y ∈ S, ‖fderiv ℝ J y‖ ≤ L) :
    ‖f (x + d) - (f x + J x d)‖ ≤ L * ‖d‖ ^ 2 := by
  have hu (y : E) (hy : y ∈ segment ℝ x (x + d)) :
      ‖fderiv ℝ f y - J x‖ ≤ L * ‖d‖ := by
    rw [(hf y (hs hy)).fderiv]
    have h := (convex_segment x (x + d)).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => hJ v (hs hv)) (fun v hv => hbound v (hs hv)) (left_mem_segment _ _ _) hy
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [add_sub_cancel_left] using norm_sub_le_of_mem_segment hy) hl)
  have h := (convex_segment x (x + d)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hf y (hs hy)).differentiableAt) hu
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simpa only [add_sub_cancel_left, sub_add_eq_sub_sub, pow_two, mul_assoc] using h

end SegmentBounds

/-- Lipschitz estimate for the sum of absolute values in the Euclidean metric. -/
theorem oneNorm_change {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    |(∑ i, |u i|) - (∑ i, |v i|)| ≤ Fintype.card ι * ‖u - v‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ι) : |(|u i| - |v i|)| ≤ ‖u - v‖ := by
    simpa only [Real.norm_eq_abs] using (abs_norm_sub_norm_le (u i) (v i)).trans
      (PiLp.norm_apply_le (u - v) i)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x d : E} {S : Set E} {L : ℝ}

theorem objective_error {f : E → ℝ} {g : E → E}
    (hs : segment ℝ x (x + d) ⊆ S)
    (hf : ∀ y ∈ S, HasGradientAt f (g y) y)
    (hl : 0 ≤ L) (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    (hbound : ∀ y ∈ S, ‖fderiv ℝ g y‖ ≤ L) :
    |f (x + d) - (f x + ⟪g x, d⟫)| ≤ L * ‖d‖ ^ 2 := by
  have hu (y : E) (hy : y ∈ segment ℝ x (x + d)) :
      ‖fderiv ℝ f y - InnerProductSpace.toDual ℝ E (g x)‖ ≤ L * ‖d‖ := by
    rw [(hf y (hs hy)).hasFDerivAt.fderiv, ← map_sub, LinearIsometryEquiv.norm_map]
    have h := (convex_segment x (x + d)).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => hg v (hs hv)) (fun v hv => hbound v (hs hv)) (left_mem_segment _ _ _) hy
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [add_sub_cancel_left] using norm_sub_le_of_mem_segment hy) hl)
  have h := (convex_segment x (x + d)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hf y (hs hy)).differentiableAt) hu
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simpa only [add_sub_cancel_left, sub_add_eq_sub_sub, pow_two, mul_assoc,
    Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using h

/-- First and second derivative bounds for the objective and constraint residual. -/
structure RegularModel (S : Set E) (f : E → ℝ) (g : E → E)
    (c : E → F) (J : E → E →L[ℝ] F) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  objective : ∀ y ∈ S, HasGradientAt f (g y) y
  gradDiff : ∀ y ∈ S, DifferentiableAt ℝ g y
  gradBound : ∀ y ∈ S, ‖g y‖ ≤ K
  hessBound : ∀ y ∈ S, ‖fderiv ℝ g y‖ ≤ K
  constraint : ∀ y ∈ S, HasFDerivAt c (J y) y
  jacDiff : ∀ y ∈ S, DifferentiableAt ℝ J y
  jacBound : ∀ y ∈ S, ‖J y‖ ≤ K
  derivBound : ∀ y ∈ S, ‖fderiv ℝ J y‖ ≤ K

variable {f : E → ℝ} {g : E → E} {c : E → F} {J : E → E →L[ℝ] F} {K : ℝ}

/-- The model mismatch is quadratic in the trial norm with a factor that grows
at most linearly in the Hessian approximation bound M. -/
theorem RegularModel.gap (h : RegularModel S f g c J K) (hs : segment ℝ x (x + d) ⊆ S)
    {ν : F → ℝ} (hl : 0 ≤ L) (hn : ∀ u v, |ν u - ν v| ≤ L * ‖u - v‖)
    {M v p σ : ℝ} {B : E →L[ℝ] E} (hm : 1 ≤ M) (hb : ‖B‖ ≤ M)
    (hv : v = (f x + σ * ν (c x)) - (f (x + d) + σ * ν (c (x + d))))
    (hp : p = -(⟪g x, d⟫ + 1 / 2 * ⟪d, B d⟫) + σ * (ν (c x) - ν (c x + J x d))) :
    |v - p| ≤ (1 + K + |σ| * L * K) * M * ‖d‖ ^ 2 := by
  have hk := h.nonneg
  have hm' : 0 ≤ M := by linarith
  have hobj := objective_error hs h.objective hk h.gradDiff h.hessBound
  have hlin := linearization_error hs h.constraint hk h.jacDiff h.derivBound
  have hν := (hn (c (x + d)) (c x + J x d)).trans (mul_le_mul_of_nonneg_left hlin hl)
  have hB : |⟪d, B d⟫| ≤ M * ‖d‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [pow_two, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left
      ((B.le_opNorm d).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
  rw [hv, hp, show f x + σ * ν (c x) - (f (x + d) + σ * ν (c (x + d))) -
        (-(⟪g x, d⟫ + 1 / 2 * ⟪d, B d⟫) + σ * (ν (c x) - ν (c x + J x d))) =
      -(f (x + d) - (f x + ⟪g x, d⟫)) + 1 / 2 * ⟪d, B d⟫ -
        σ * (ν (c (x + d)) - ν (c x + J x d)) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (add_le_add (add_le_add hobj (mul_le_mul_of_nonneg_left hB (by norm_num)))
    (mul_le_mul_of_nonneg_left hν (abs_nonneg _))).trans ?_
  calc
    _ ≤ M * (K * ‖d‖ ^ 2) + M * ‖d‖ ^ 2 + M * (|σ| * (L * (K * ‖d‖ ^ 2))) := by
      exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hm)
        (mul_le_of_le_one_left (by positivity) (by norm_num))) (le_mul_of_one_le_left
          (by positivity) hm)
    _ = _ := by ring

end TrustRegion
