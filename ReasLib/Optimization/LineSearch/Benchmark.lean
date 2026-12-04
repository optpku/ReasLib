/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Compact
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

end LineSearch
