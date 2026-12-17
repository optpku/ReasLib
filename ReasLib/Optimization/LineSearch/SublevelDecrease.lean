/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient decrease bound on a closed sublevel set

The line segment up to the quadratic model step is not assumed to lie in the
sublevel set. Continuous induction keeps the ray there while its slope is
strictly negative. This works for nonconvex sublevels.
-/

public section

namespace LineSearch

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x d : E} {b L : ℝ}

/-- The quadratic model trial and its decrease need gradient control only
on the part of the ray in the original sublevel. -/
theorem sublevel_trial_decrease
    (hK : IsClosed {y | f y ≤ b}) (hx : f x ≤ b)
    (hf : ∀ y, f y ≤ b → DifferentiableAt ℝ f y)
    (hL : 0 < L)
    (hLip : ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ b →
      ‖gradient f (x + t • d) - gradient f x‖ ≤ L * ‖t • d‖)
    (hneg : inner ℝ (gradient f x) d < 0) :
    let a := -inner ℝ (gradient f x) d
    let M := L * ‖d‖^2
    (∀ t ∈ Icc 0 (a / M), f (x + t • d) ≤ b) ∧
      a^2 / (2 * M) ≤ f x - f (x + (a / M) • d) := by
  let a := -inner ℝ (gradient f x) d
  let M := L * ‖d‖^2
  have ha : 0 < a := neg_pos.mpr hneg
  have hd : d ≠ 0 := by rintro rfl; simp at hneg
  have hM : 0 < M := by unfold M; positivity
  have hT := div_pos ha hM
  let P (t : ℝ) := x + t • d
  let F (t : ℝ) := f (P t)
  let m (t : ℝ) := inner ℝ (gradient f (P t)) d
  have hP (t : ℝ) : HasDerivAt P d t := by
    simpa [P] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hF (t : ℝ) (ht : F t ≤ b) : HasDerivAt F (m t) t := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, F, m] using
      (hf (P t) ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hP t)
  have bound (t : ℝ) (ht : 0 ≤ t) (hk : F t ≤ b) : m t ≤ -a + t * M := by
    have he := (real_inner_le_norm (gradient f (P t) - gradient f x) d).trans
      (mul_le_mul_of_nonneg_right (hLip t ht hk) (norm_nonneg d))
    rw [inner_sub_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at he
    unfold m a M
    linarith
  have hray : Icc 0 (a / M) ⊆ {t | F t ≤ b} := by
    have hcl : IsClosed {t | F t ≤ b} :=
      hK.preimage (show Continuous P from continuous_iff_continuousAt.mpr
        fun t => (hP t).continuousAt)
    apply (hcl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    · simpa [F, P] using hx
    rintro t ⟨ht, ht₀, hlt⟩
    have hm : m t < 0 := by linarith [bound t ht₀ ht, (lt_div_iff₀ hM).mp hlt]
    have hlim := ((hF t ht).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hm)] with u hu h
    change slope F t u < 0 at h
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr (show t < u from hu)), zero_mul,
      sub_neg] at h
    exact h.le.trans ht
  refine ⟨hray, ?_⟩
  let G (t : ℝ) := F t + a * t - t^2 * M / 2
  have hG (t : ℝ) (ht : t ∈ Icc 0 (a / M)) :
      HasDerivAt G (m t + a - t * M) t := by
    have h := hasDerivAt_id' t
    convert! ((hF t (hray ht)).add (h.const_mul a)).sub (((h.pow 2).mul_const M).div_const 2)
      using 1
    all_goals first | rfl | ring
  have hmono : AntitoneOn G (Icc 0 (a / M)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hG t ht').deriv]
    linarith [bound t ht'.1 (hray ht')]
  have h := hmono (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  have hq : a * (a / M) - (a / M)^2 * M / 2 = a^2 / (2 * M) := by field_simp; ring
  change a^2 / (2 * M) ≤ f x - F (a / M)
  have h₀ : F 0 = f x := by simp [F, P]
  unfold G at h
  rw [h₀] at h
  linarith

end LineSearch
