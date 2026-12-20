/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReasLib.Analysis.Convex.Abs
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuously differentiable convex functions on the real line

The exponential, the absolute power `t ↦ |t| ^ p` for `p > 1`, and the penalty
`t ↦ |t| - log (1 + |t|)` are continuously differentiable and convex on the
whole real line. For the functions built from absolute value, the module
also handles differentiability at the origin.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 2.1.1.
-/

open Set Filter
open scoped Topology

namespace Real

private theorem convexOn_comp_abs {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ici 0) g)
    (hmono : MonotoneOn g (Ici 0)) :
    ConvexOn ℝ univ (fun x ↦ g |x|) := by
  have himage : (fun x : ℝ ↦ |x|) '' univ = Ici 0 := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact abs_nonneg x
    · intro hy
      exact ⟨y, mem_univ y, abs_of_nonneg hy⟩
  rw [← himage] at hg hmono
  exact hg.comp Real.convexOn_abs hmono

/-- The real exponential is continuously differentiable and convex on the whole real line. -/
public theorem convexC1On_exp : ConvexC1On univ Real.exp :=
  ⟨(Real.contDiff_exp : ContDiff ℝ 1 Real.exp).contDiffOn, convexOn_exp⟩

/-- For a real exponent `p > 1`, the absolute power `t ↦ |t| ^ p` is continuously differentiable
and convex on the whole real line. -/
public theorem convexC1On_abs_rpow (p : ℝ) (hp : 1 < p) :
    ConvexC1On univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨?_, ?_⟩
  · -- On the real line, the norm power is the absolute power.
    simpa only [Real.norm_eq_abs] using
      (contDiff_norm_rpow hp : ContDiff ℝ 1 (fun t : ℝ ↦ ‖t‖ ^ p)).contDiffOn
  · exact convexOn_comp_abs (convexOn_rpow hp.le)
      (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hp.le))

private theorem hasDerivAt_sub_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (u / (1 + u)) u := by
  have hpos : 0 < 1 + u := by positivity
  have hlog := ((hasDerivAt_id u).const_add 1).log
    (show 1 + id u ≠ 0 from hpos.ne')
  have hval : 1 - 1 / (1 + u) = u / (1 + u) := by
    field_simp [hpos.ne']
    ring
  have hsub := (hasDerivAt_id u).sub hlog
  change HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (1 - 1 / (1 + u)) u at hsub
  rwa [hval] at hsub

private theorem hasDerivAt_abs_sub_log_one_add_abs_zero :
    HasDerivAt (fun t : ℝ ↦ |t| - Real.log (1 + |t|)) 0 0 := by
  -- The two log bounds give a quadratic bound at the absolute-value junction.
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp only [zero_add, abs_zero, add_zero, Real.log_one, sub_zero]
  have hlim : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((continuous_abs.continuousAt : ContinuousAt abs (0 : ℝ)).div_const 2).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (hlim.mono_left nhdsWithin_le_nhds)
  by_cases ht : t = 0
  · simp [ht]
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  have hnonneg : 0 ≤ |t| - Real.log (1 + |t|) := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| by positivity)
    linarith
  have hquad : |t| - Real.log (1 + |t|) ≤ |t| ^ 2 / 2 := by
    calc
      |t| - Real.log (1 + |t|) ≤ |t| - 2 * |t| / (|t| + 2) :=
        sub_le_sub_left (Real.le_log_one_add_of_nonneg (abs_nonneg t)) _
      _ = |t| ^ 2 / (|t| + 2) := by
        have hden : |t| + 2 ≠ 0 := by positivity
        field_simp [hden]
        ring
      _ ≤ |t| ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [abs_nonneg t])
  calc
    ‖t⁻¹ • (|t| - Real.log (1 + |t|))‖ = (|t| - Real.log (1 + |t|)) / |t| := by
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg hnonneg,
        div_eq_mul_inv, mul_comm]
    _ ≤ |t| ^ 2 / 2 / |t| := div_le_div_of_nonneg_right hquad ht_abs.le
    _ = |t| / 2 := by
      field_simp [ht_abs.ne']

/-- The logarithmic penalty `t ↦ |t| - log (1 + |t|)` is continuously differentiable and convex
on the whole real line, including at zero. -/
public theorem convexC1On_abs_sub_log_one_add_abs :
    ConvexC1On univ (fun t : ℝ ↦ |t| - Real.log (1 + |t|)) := by
  refine ⟨?_, ?_⟩
  · have hderiv (x : ℝ) :
        HasDerivAt (fun t : ℝ ↦ |t| - Real.log (1 + |t|)) (x / (1 + |x|)) x := by
      by_cases hx : x = 0
      · simpa [hx] using hasDerivAt_abs_sub_log_one_add_abs_zero
      have hout := hasDerivAt_sub_log_one_add (abs_nonneg x)
      obtain hxneg | hxpos := lt_or_gt_of_ne hx
      · simpa only [Function.comp_def, mul_neg_one, abs_of_neg hxneg, neg_div, neg_neg]
          using hout.comp x (hasDerivAt_abs_neg hxneg)
      · simpa only [Function.comp_def, mul_one, abs_of_pos hxpos]
          using hout.comp x (hasDerivAt_abs_pos hxpos)
    apply ContDiff.contDiffOn
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
    have hderiv_eq : deriv (fun t : ℝ ↦ |t| - Real.log (1 + |t|)) =
        (fun x ↦ x / (1 + |x|)) := funext fun x ↦ (hderiv x).deriv
    rw [hderiv_eq]
    exact continuous_id.div (continuous_const.add continuous_abs) (fun x ↦ by positivity)
  · -- The outer penalty is convex and nondecreasing on the nonnegative ray.
    have hlog : ConcaveOn ℝ (Ici (1 : ℝ)) Real.log :=
      strictConcaveOn_log_Ioi.concaveOn.subset
        (fun u hu ↦ show 0 < u from zero_lt_one.trans_le (show 1 ≤ u from hu)) (convex_Ici 1)
    have hpreimage : (fun u : ℝ ↦ 1 + u) ⁻¹' Ici 1 = Ici 0 := by
      ext u
      change (1 ≤ 1 + u) ↔ 0 ≤ u
      constructor <;> intro h <;> linarith
    have hshift : ConcaveOn ℝ (Ici 0) (fun u : ℝ ↦ Real.log (1 + u)) := by
      simpa only [hpreimage, Function.comp_def] using hlog.translate_right 1
    refine convexOn_comp_abs ((convexOn_id (convex_Ici (0 : ℝ))).sub hshift) ?_
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (f' := fun u ↦ u / (1 + u)) ?_ ?_ ?_
    · refine continuousOn_id.sub ((continuousOn_const.add continuousOn_id).log ?_)
      intro u hu
      have hu0 : 0 ≤ u := hu
      exact (show 0 < 1 + u by positivity).ne'
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      exact (hasDerivAt_sub_log_one_add hu0).hasDerivWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      positivity

end Real
