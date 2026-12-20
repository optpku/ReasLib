/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Real analyticity of absolute value

The absolute value is real analytic exactly away from zero. Near a positive
point it agrees with the identity, and near a negative point it agrees with
the negative identity. Its failure to be differentiable at zero rules out
analyticity there.

For every real exponent `p`, the absolute-value power `t ↦ |t| ^ p` is
real analytic at each nonzero point, where it locally agrees with
`t ↦ Real.exp (Real.log |t| * p)`.
-/

@[expose] public section

/-- `|x|` is not real analytic at `0`. -/
lemma Real.not_analyticAt_abs_zero :
    ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 := by
  intro hAnalytic
  have hDiffAbs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    simpa using hAnalytic.differentiableAt
  exact
    (not_differentiableAt_abs_zero : ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0) hDiffAbs

/-- at positive points, `|x|` agrees locally with `x`. -/
private lemma Real.AbsAnalytic.eventuallyEq_id_of_pos
    {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => x) := by
  filter_upwards [Ioi_mem_nhds ha] with x hx
  have hxPos : 0 < x := by
    simpa using hx
  simp [abs_of_pos hxPos]

/-- at negative points, `|x|` agrees locally with `-x`. -/
private lemma Real.AbsAnalytic.eventuallyEq_neg_of_neg
    {a : ℝ} (ha : a < 0) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => -x) := by
  filter_upwards [Iio_mem_nhds ha] with x hx
  have hxNeg : x < 0 := by
    simpa using hx
  simp [abs_of_neg hxNeg]

/-- `|x|` is real analytic at every nonzero real point. -/
lemma Real.analyticAt_abs_of_ne_zero
    {a : ℝ} (ha : a ≠ 0) :
    AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  have hzero : 0 ≠ a := ha.symm
  rcases lt_or_gt_of_ne hzero with hpos | hneg
  · have hEq : (fun x : ℝ => x) =ᶠ[nhds a] (fun x : ℝ => |x|) :=
      (Real.AbsAnalytic.eventuallyEq_id_of_pos hpos).symm
    exact (analyticAt_id (𝕜 := ℝ) (z := a)).congr hEq
  · have hEq : (fun x : ℝ => -x) =ᶠ[nhds a] (fun x : ℝ => |x|) :=
      (Real.AbsAnalytic.eventuallyEq_neg_of_neg hneg).symm
    have hNegId : AnalyticAt ℝ (fun x : ℝ => -x) a :=
      (analyticAt_id (𝕜 := ℝ) (z := a)).neg
    exact hNegId.congr hEq

/-- for `f(x) = |x|`, the function is not differentiable at `0`, hence
not real analytic at `0`; moreover, for every `a ≠ 0`, `f` is real analytic at `a`. -/
theorem Real.abs_analyticity :
    ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
      ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 ∧
        ∀ a : ℝ, a ≠ 0 → AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  constructor
  · simpa using
      (not_differentiableAt_abs_zero : ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0)
  constructor
  · exact Real.not_analyticAt_abs_zero
  · intro a ha
    exact Real.analyticAt_abs_of_ne_zero ha

open Filter Set in
/-- For any real exponent `p`, the function `t ↦ |t| ^ p` is real analytic
at every nonzero real point. -/
lemma Real.analyticAt_abs_rpow {x : ℝ} (hx : x ≠ 0) (p : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ |t| ^ p) x := by
  have hAbs := Real.analyticAt_abs_of_ne_zero hx
  -- On this neighborhood the power is the exponential of a multiple of the logarithm.
  have hLog : AnalyticAt ℝ (fun t : ℝ ↦ Real.log |t| * p) x :=
    (hAbs.log (abs_pos.mpr hx)).mul (analyticAt_const (v := p))
  have hExp : AnalyticAt ℝ Real.exp (Real.log |x| * p) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic _
  have hComp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log |t| * p)) x :=
    hExp.comp (f := fun t : ℝ ↦ Real.log |t| * p) hLog
  refine hComp.congr ?_
  filter_upwards [(isOpen_ne.preimage continuous_id).mem_nhds hx] with t ht
  exact (Real.rpow_def_of_pos (abs_pos.mpr ht) p).symm
