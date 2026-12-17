/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Optimization.LineSearch.Step
import ReasLib.Optimization.LineSearch.DescentDirection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eventual contraction in steepest descent

For an exact ray search the gradients at consecutive points are orthogonal.
Near a coercive stationary point, symmetry of the linearization allows us to
transfer this orthogonality to an estimate on the sum of the two errors.

## References

* W. Sun and Y.-X. Yuan, *Optimization Theory and Methods*, Theorem 3.1.6.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient at the end of an exact negative-gradient step is orthogonal
to the starting gradient. This includes zero steps. -/
theorem IsExactLineSearchStepOnNonnegativeRay.orthogonal_gradient
    {f : E → ℝ} {x y : E} {α : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x (-(gradient f x)) α)
    (hy : y = x - α • gradient f x) (hfy : DifferentiableAt ℝ f y) :
    inner ℝ (gradient f y) (gradient f x) = 0 := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  have hd : IsDescentDirectionAt f x (-(gradient f x)) := by
    rw [isDescentDirectionAt_iff, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg))
  have hα : 0 < α := by
    rcases h.nonneg.eq_or_lt with ha | ha
    · obtain ⟨δ, hδ, hdrop⟩ := hd.exists_localDecrease_lineSearchObjective
      subst α
      exact False.elim ((hdrop _ (half_pos hδ) (half_lt_self hδ)).not_ge
        (h.optimal (half_pos hδ).le))
    exact ha
  have hp : HasDerivAt (fun t : ℝ => x + t • (-(gradient f x))) (-(gradient f x)) α := by
    simpa using (((hasDerivAt_id' α).smul_const (-(gradient f x))).const_add x)
  rw [sub_eq_add_neg, ← smul_neg] at hy
  subst y
  have hd' : HasDerivAt (LineSearch.profile f x (-(gradient f x)))
      (inner ℝ (gradient f (x + α • (-(gradient f x)))) (-(gradient f x))) α :=
    by
      have hh := hfy.hasGradientAt.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := f)
        (l' := (InnerProductSpace.toDual ℝ E) (gradient f (x + α • (-(gradient f x))))) α hh hp
  have h0 := (h.isMinOn.isLocalMin (Ici_mem_nhds hα)).hasDerivAt_eq_zero hd'
  rwa [inner_neg_right, neg_eq_zero] at h0

omit [CompleteSpace E] in
private lemma pairing_lower_bound {m α : ℝ} (hm : 0 < m)
    {A : E →L[ℝ] E} (hs : A.IsSymmetric)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ inner ℝ (A u) u)
    {u v g h : E} (hu : ‖g - A u‖ ≤ m / 4 * ‖u‖) (hv : ‖h - A v‖ ≤ m / 4 * ‖v‖)
    (hstep : u - v = α • g) (ho : inner ℝ h g = 0) :
    m / 2 * ‖u‖^2 ≤ inner ℝ g (u+v) := by
  have h0 : inner ℝ h (u-v) = 0 := by rw [hstep, real_inner_smul_right, ho, mul_zero]
  have h1 : inner ℝ (A u - g) (u+v) ≤ m / 4 * ‖u‖ * (‖u‖+‖v‖) := by
    apply (real_inner_le_norm _ _).trans
    rw [norm_sub_rev]
    exact mul_le_mul hu (norm_add_le _ _) (norm_nonneg _) (by positivity)
  have h2 : inner ℝ (h - A v) (u-v) ≤ m / 4 * ‖v‖ * (‖u‖+‖v‖) := by
    apply (real_inner_le_norm _ _).trans
    exact mul_le_mul hv (norm_sub_le _ _) (norm_nonneg _) (by positivity)
  have hsym : inner ℝ (A u) v = inner ℝ (A v) u := (hs u v).trans (real_inner_comm _ _)
  rw [inner_sub_left, inner_add_right, hsym] at h1
  rw [inner_sub_left, h0, inner_sub_right] at h2
  linarith only [h1, h2, hA u, hA v, mul_nonneg hm.le (sq_nonneg ‖v‖),
    mul_nonneg hm.le (sq_nonneg (‖u‖ - ‖v‖))]

omit [CompleteSpace E] in
private lemma distance_step {m α L t : ℝ} {u v g h : E}
    (hm : 0 < m) (hL : 0 < L) (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (htL : t ≤ m / 2 / L) (ha : 0 ≤ α)
    (hp : m / 2 * ‖u‖^2 ≤ inner ℝ g (u+v))
    (hstep : u - v = α • g) (ho : inner ℝ h g = 0) (hlip : ‖g-h‖ ≤ L * ‖u-v‖) :
    ‖v‖ ≤ (1 - t / 2) * ‖u‖ := by
  have hid : ‖u‖ ^ 2 - ‖v‖ ^ 2 = α * inner ℝ g (u + v) := by
    rw [← real_inner_smul_left, ← hstep, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  by_cases hg : g = 0
  · rw [hg, inner_zero_left] at hp hid
    have hu : ‖u‖ = 0 := by
      by_contra hne
      exact (mul_pos (half_pos hm) (sq_pos_of_ne_zero hne)).not_ge hp
    rw [hu] at hid ⊢
    nlinarith only [hid]
  have hng := norm_pos_iff.mpr hg
  have hg' : ‖g‖ ≤ ‖g - h‖ := by
    apply le_of_mul_le_mul_right _ hng
    have he := real_inner_le_norm (g-h) g
    rwa [inner_sub_left, ho, sub_zero, real_inner_self_eq_norm_sq, sq] at he
  rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, ← mul_assoc] at hlip
  have hα : 1 ≤ L * α := by
    apply le_of_mul_le_mul_right _ hng
    rw [one_mul]
    exact hg'.trans hlip
  have hmul : t ≤ α * (m / 2) := by
    calc
      t ≤ t * (L * α) := le_mul_of_one_le_right ht.le hα
      _ = α * (t * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mp htL) ha
  have hdiff : t * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp ha)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  nlinarith only [hdiff, sq_nonneg (t * ‖u‖)]

/-- Exact steepest descent converging to a stationary point with coercive Hessian
eventually contracts the distance to the point, including the case of a stationary tail.
No global upper Hessian bound is needed. -/
theorem eventuallyLinear_steepestDescent_of_coercive_hessian
    {f : E → ℝ} {z : E} {m : ℝ} {x : ℕ → E} {α : ℕ → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hz : gradient f z = 0)
    (hm : 0 < m) (hA : ∀ u, m * ‖u‖^2 ≤ inner ℝ (hessian f z u) u)
    (hx : Tendsto x atTop (𝓝 z))
    (hs : ∀ᶠ k in atTop,
      IsExactLineSearchStepOnNonnegativeRay f (x k) (-(gradient f (x k))) (α k) ∧
      x (k+1) = x k - α k • gradient f (x k)) :
    HasEventuallyLinearConvergenceTo x z := by
  have hc : ContDiffAt ℝ 1 (gradient f) z := hf.gradient_succ (n := 1)
  obtain ⟨K, s, hsz, hl⟩ := hc.exists_lipschitzOnWith
  let L := (K : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let t := min (1 / 2) (m / 2 / L)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have he := (hc.differentiableAt (by norm_num)).hasFDerivAt.isLittleO.def
    (show 0 < m / 4 by positivity)
  simp only [hz, sub_zero] at he
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint hf)
  have hy : Tendsto (fun k => x (k+1)) atTop (𝓝 z) := hx.comp (tendsto_add_atTop_nat 1)
  refine ⟨hx, 1 - t / 2, ⟨by linarith, by linarith⟩, ?_⟩
  filter_upwards [hs, hx.eventually he, hy.eventually he, hx.eventually_mem hsz,
    hy.eventually_mem hsz, hy.eventually (hf.eventually (by norm_num))] with k h hu hv h1 h2 hfy
  obtain ⟨hs', hstep⟩ := h
  have ho := hs'.orthogonal_gradient hstep (hfy.differentiableAt (by norm_num))
  have hsub : (x k - z) - (x (k+1) - z) = α k • gradient f (x k) := by
    rw [sub_sub_sub_cancel_right, hstep, sub_sub_cancel]
  rw [← hessian_def] at hu hv
  have hp := pairing_lower_bound hm hsym hA hu hv hsub ho
  apply distance_step hm hL ht ht1 (min_le_right _ _) hs'.nonneg hp hsub ho
  rw [sub_sub_sub_cancel_right]
  have hdist := hl.dist_le_mul _ h1 _ h2
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
