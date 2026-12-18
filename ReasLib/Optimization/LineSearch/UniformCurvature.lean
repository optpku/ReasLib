/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.HessianLowerBound
public import ReasLib.Optimization.LineSearch.Step
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A unique exact line search from uniform curvature

For a descent direction the first zero of the directional derivative lies
between zero and the minimizer of the lower quadratic support. An upper
curvature bound and compactness of the ambient space are unnecessary.
-/

public section

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {f : E → ℝ} {x d : E} {m : ℝ}

/-- The decrease test is a global minimum on the ray. We give a finite
interval for the search, the endpoint orthogonality and the unique step. -/
theorem exists_unique_exact_of_support (hm : 0 < m)
    (hcont : Continuous (gradient f))
    (hs : ∀ x y, f x + inner ℝ (gradient f x) (y-x) + m/2 * ‖y-x‖^2 ≤ f y)
    (hd : inner ℝ (gradient f x) d < 0) :
    ∃ a : ℝ, 0 < a ∧ a ≤ -inner ℝ (gradient f x) d / (m*‖d‖^2) ∧
      IsExactLineSearchStepOnNonnegativeRay f x d a ∧
      inner ℝ (gradient f (x + a • d)) d = 0 ∧
      ∀ b, IsExactLineSearchStepOnNonnegativeRay f x d b → b = a := by
  have hn : d ≠ 0 := fun he => by simp [he] at hd
  have hnorm := norm_pos_iff.mpr hn
  let g (t : ℝ) := inner ℝ (gradient f (x + t • d)) d
  have hg : Continuous g :=
    (hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  let b := -inner ℝ (gradient f x) d / (m*‖d‖^2)
  have hb : 0 < b := div_pos (neg_pos.mpr hd) (by positivity)
  have hzero : g 0 < 0 := by simpa [g] using hd
  have hslope : 0 ≤ g b := by
    have hl := hs x (x + b • d)
    have hr := hs (x + b • d) x
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hb] at hl
    rw [show x - (x + b • d) = -(b • d) by simp,
      inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hb] at hr
    have he : b * (m*‖d‖^2) = -inner ℝ (gradient f x) d :=
      div_mul_cancel₀ _ (by positivity)
    apply le_of_mul_le_mul_left _ hb
    unfold g
    linarith only [hl,hr,congrArg (b*·) he]
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc hb.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g b) from ⟨hzero.le,hslope⟩)
  have hp := lt_of_le_of_ne ha.1 (fun he => by rw [← he] at hroot; exact hzero.ne hroot)
  have hmin (t : ℝ) :
      f (x + a • d) + m/2 * ‖(t-a) • d‖^2 ≤ f (x + t • d) := by
    have ht := hs (x + a • d) (x + t • d)
    rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_right] at ht
    change inner ℝ (gradient f (x + a • d)) d = 0 at hroot
    rwa [hroot, mul_zero, add_zero] at ht
  refine ⟨a, hp, ha.2, ⟨hp.le, ?_⟩, hroot, ?_⟩
  · intro t _
    exact (le_add_of_nonneg_right (by positivity)).trans (hmin t)
  · intro t ht
    by_contra he
    have hne := smul_ne_zero (sub_ne_zero.mpr he) hn
    have hh : f (x + t • d) ≤ f (x + a • d) := ht.optimal hp.le
    have hpos : 0 < m/2 * ‖(t-a) • d‖^2 :=
      mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hne) _)
    linarith only [hh, hmin t, hpos]

/-- In particular any global positive Hessian lower bound suffices. -/
theorem exists_unique_exact_of_hessian (hm : 0 < m) (hf : ContDiff ℝ 2 f)
    (hl : ∀ x v, m*‖v‖^2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v)
    (hd : inner ℝ (gradient f x) d < 0) :
    ∃ a : ℝ, 0 < a ∧ a ≤ -inner ℝ (gradient f x) d / (m*‖d‖^2) ∧
      IsExactLineSearchStepOnNonnegativeRay f x d a ∧
      inner ℝ (gradient f (x + a • d)) d = 0 ∧
      ∀ b, IsExactLineSearchStepOnNonnegativeRay f x d b → b = a := by
  apply exists_unique_exact_of_support hm _ (hf.first_order_of_hessian_lower_bound f m hl) hd
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

end LineSearch
