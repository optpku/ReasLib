/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import ReasLib.Optimization.LineSearch.GoldenSection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Scalar line-search benchmarks

The profile `sin(t)^6 * tan(1 - t) * exp(30 * t)` attains a maximum on
`[0, 1]`. Negating the profile turns its maximizers into minimizers.
For `exp(-t) + exp(t)` on `[-1, 1]`, the first golden-section probes have
equal values, and both possible retained intervals contain the minimizer at zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

noncomputable section

open Set

namespace LineSearch

/-- The real line-search objective `x ↦ (Real.sin x)^6 * (Real.tan (1 - x) * Real.exp (30 * x))`. -/
@[expose]
def sinPowTanExp (x : ℝ) : ℝ :=
  (Real.sin x) ^ (6 : ℕ) * (Real.tan (1 - x) * Real.exp (30 * x))

/-- The minimization profile obtained by taking the pointwise negative of `sinPowTanExp`. -/
@[expose]
def negSinPowTanExp (x : ℝ) : ℝ :=
  -sinPowTanExp x

/-- The sine-power, tangent, and exponential objective vanishes at the left endpoint `0`. -/
theorem sinPowTanExp_zero :
    sinPowTanExp 0 = 0 := by
  simp [sinPowTanExp]

/-- The negated objective also vanishes at the left endpoint `0`. -/
theorem negSinPowTanExp_zero :
    negSinPowTanExp 0 = 0 := by
  simp [negSinPowTanExp, sinPowTanExp_zero]

/-- The sine-power, tangent, and exponential objective is continuous on the closed unit interval. -/
theorem continuousOn_sinPowTanExp :
    ContinuousOn sinPowTanExp (Icc (0 : ℝ) 1) := by
  have hSin :
      ContinuousOn (fun x : ℝ ↦ (Real.sin x) ^ (6 : ℕ)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_sin.pow 6).continuousOn
  have hTan :
      ContinuousOn (fun x : ℝ ↦ Real.tan (1 - x)) (Icc (0 : ℝ) 1) := by
    refine Real.continuousOn_tan_Ioo.comp (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    constructor
    · linarith [Real.pi_div_two_pos, hx.2]
    · have hPi : (1 : ℝ) < Real.pi / 2 := by
        linarith [Real.pi_gt_three]
      linarith [hx.1, hPi]
  have hExp :
      ContinuousOn (fun x : ℝ ↦ Real.exp (30 * x)) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).rexp.continuousOn
  change
    ContinuousOn
      (fun x : ℝ ↦ (Real.sin x) ^ (6 : ℕ) * (Real.tan (1 - x) * Real.exp (30 * x)))
      (Icc (0 : ℝ) 1)
  exact hSin.mul (hTan.mul hExp)

/-- The negated objective is continuous on the closed unit interval. -/
theorem continuousOn_negSinPowTanExp :
    ContinuousOn negSinPowTanExp (Icc (0 : ℝ) 1) := by
  change ContinuousOn (fun x ↦ -sinPowTanExp x) (Icc (0 : ℝ) 1)
  exact continuousOn_sinPowTanExp.neg

/-- The sine-power, tangent, and exponential objective attains its maximum
at a point of the closed unit interval. -/
theorem exists_isMaxOn_sinPowTanExp :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMaxOn sinPowTanExp (Icc (0 : ℝ) 1) x := by
  exact isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩
    continuousOn_sinPowTanExp

/-- A real point maximizes `sinPowTanExp` on the closed unit interval exactly when it
minimizes the negated profile on that interval. -/
theorem isMaxOn_sinPowTanExp_iff_isMinOn_negSinPowTanExp
    {x : ℝ} :
    IsMaxOn sinPowTanExp (Icc (0 : ℝ) 1) x ↔
      IsMinOn negSinPowTanExp (Icc (0 : ℝ) 1) x := by
  constructor
  · intro h
    change IsMinOn (fun y ↦ -sinPowTanExp y) (Icc (0 : ℝ) 1) x
    exact h.neg
  · intro h
    have hneg :
        IsMaxOn (fun y ↦ -negSinPowTanExp y) (Icc (0 : ℝ) 1) x :=
      h.neg
    simpa [negSinPowTanExp] using hneg

/-- The negated objective attains its minimum at a point of the closed unit interval. -/
theorem exists_isMinOn_negSinPowTanExp :
    ∃ x ∈ Icc (0 : ℝ) 1,
      IsMinOn negSinPowTanExp (Icc (0 : ℝ) 1) x := by
  rcases exists_isMaxOn_sinPowTanExp with ⟨x, hx, hmax⟩
  exact ⟨x, hx, (isMaxOn_sinPowTanExp_iff_isMinOn_negSinPowTanExp).mp hmax⟩

/-- The symmetric exponential objective `t ↦ Real.exp (-t) + Real.exp t`. -/
@[expose]
def expAddExpNeg (t : ℝ) : ℝ :=
  Real.exp (-t) + Real.exp t

/-- The derivative `t ↦ Real.exp t - Real.exp (-t)` of `expAddExpNeg`. -/
@[expose]
def expAddExpNegDeriv (t : ℝ) : ℝ :=
  Real.exp t - Real.exp (-t)

/-- The symmetric exponential sum has derivative `Real.exp t - Real.exp (-t)` at `t`. -/
theorem hasDerivAt_expAddExpNeg (t : ℝ) :
    HasDerivAt expAddExpNeg (expAddExpNegDeriv t) t := by
  have hId : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have hSum := hId.neg.exp.add (Real.hasDerivAt_exp t)
  change HasDerivAt expAddExpNeg (Real.exp (-t) * (-1) + Real.exp t) t at hSum
  simpa [expAddExpNegDeriv, sub_eq_add_neg, add_comm] using hSum

/-- The first `0.618` comparison points on `[-1, 1]` give equal objective values for
`expAddExpNeg`. -/
theorem expAddExpNeg_goldenProbeValues_eq :
    expAddExpNeg goldenLeftProbe =
      expAddExpNeg goldenRightProbe := by
  rw [goldenLeftProbe_eq_neg_rightProbe]
  simp [expAddExpNeg, add_comm]

/-- The first golden-section comparison for the symmetric exponential objective on
`[-1, 1]` permits either closed candidate interval when equal values allow both branches. -/
theorem expAddExpNeg_goldenRetainedInterval_iff (I : Set ℝ) :
    ((expAddExpNeg goldenLeftProbe ≤
          expAddExpNeg goldenRightProbe ∧
        I = goldenLeftInterval) ∨
      (expAddExpNeg goldenRightProbe ≤
          expAddExpNeg goldenLeftProbe ∧
        I = goldenRightInterval)) ↔
      I = goldenLeftInterval ∨
        I = goldenRightInterval := by
  exact goldenRetainedInterval_iff_of_eq expAddExpNeg (-1) 1
    goldenLeftProbe goldenRightProbe I expAddExpNeg_goldenProbeValues_eq

/-- The symmetric exponential sum is bounded below by `2` on all real inputs. -/
lemma two_le_expAddExpNeg (t : ℝ) :
    2 ≤ expAddExpNeg t := by
  -- Unfold the objective so the standard exponential lower bounds apply directly.
  dsimp [expAddExpNeg]
  -- Adding the estimates at `t` and `-t` cancels the linear terms and leaves `2`.
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

/-- The symmetric exponential sum takes the value `2` at the origin. -/
lemma expAddExpNeg_zero :
    expAddExpNeg 0 = 2 := by
  -- Evaluate both exponential terms at `0` to identify the minimum value candidate.
  norm_num [expAddExpNeg]

/-- `expAddExpNeg` attains its minimum on the initial interval `[-1, 1]` at `0`.
-/
theorem expAddExpNeg_isMinOn_Icc :
    IsMinOn expAddExpNeg (Icc (-1 : ℝ) 1) 0 := by
  -- Rewrite `IsMinOn` as the pointwise lower-bound property on the interval.
  refine isMinOn_iff.mpr ?_
  intro x hx
  -- The interval hypothesis is unused because the lower bound holds globally on `ℝ`.
  simpa [expAddExpNeg_zero] using two_le_expAddExpNeg x

/-- `expAddExpNeg` attains its minimum on the left retained `0.618` interval at
`0`. -/
theorem expAddExpNeg_isMinOn_goldenLeftInterval :
    IsMinOn expAddExpNeg goldenLeftInterval 0 := by
  exact expAddExpNeg_isMinOn_Icc.of_subset
    goldenLeftInterval_subset

/-- `expAddExpNeg` attains its minimum on the right retained `0.618` interval at
`0`. -/
theorem expAddExpNeg_isMinOn_goldenRightInterval :
    IsMinOn expAddExpNeg goldenRightInterval 0 := by
  exact expAddExpNeg_isMinOn_Icc.of_subset
    goldenRightInterval_subset

end LineSearch
