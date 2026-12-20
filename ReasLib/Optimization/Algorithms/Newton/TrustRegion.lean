/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel
public import ReasLib.Optimization.Algorithms.RegularizedNewton.Step
public import Mathlib.Order.Filter.Extr

/-!
# Trust-region Newton steps and shifted Hessian updates

The trust-region model compares a candidate displacement against the
quadratic model on the closed ball of the specified positive radius.
The shifted Hessian update subtracts the solution of the shifted system
with the gradient as its right-hand side. Its multiplier condition sets
the shift to zero for a step strictly inside the radius and requires a
positive shift when the step norm reaches or exceeds the radius.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 4
-/

public section

noncomputable section

namespace Newton.TrustRegion

universe u

variable {H : Type u} [NormedAddCommGroup H]

/-- The trust-region multiplier `γ` vanishes when the step norm is strictly below the
radius `Δ` and is positive when the step norm is at least `Δ`. -/
@[expose] def IsMultiplierActive (s : H) (Δ γ : ℝ) : Prop :=
  (‖s‖ < Δ → γ = 0) ∧ (Δ ≤ ‖s‖ → 0 < γ)

/-- Multiplier activity is equivalent to vanishing below the radius and positivity
at or above it. -/
theorem isMultiplierActive_iff (s : H) (Δ γ : ℝ) :
    IsMultiplierActive s Δ γ ↔ (‖s‖ < Δ → γ = 0) ∧ (Δ ≤ ‖s‖ → 0 < γ) :=
  Iff.rfl

namespace IsMultiplierActive

/-- An active trust-region multiplier vanishes for a step strictly inside the ball. -/
theorem eq_zero_of_norm_lt {s : H} {Δ γ : ℝ}
    (hActive : IsMultiplierActive s Δ γ) (hs : ‖s‖ < Δ) : γ = 0 :=
  hActive.1 hs

/-- An active trust-region multiplier is positive when the step norm is at least the radius. -/
theorem pos_of_le_norm {s : H} {Δ γ : ℝ}
    (hActive : IsMultiplierActive s Δ γ) (hs : Δ ≤ ‖s‖) : 0 < γ :=
  hActive.2 hs

end IsMultiplierActive

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The trust-region radius `Δ` is positive and the Newton quadratic model at `f`
has value at `s` no greater than its value anywhere in the closed ball of radius
`Δ` centered at zero. -/
@[expose] def IsStep (J : H → ℝ) (f s : H) (Δ : ℝ) : Prop :=
  0 < Δ ∧ IsMinOn (Newton.quadraticModel J f) (Metric.closedBall (0 : H) Δ) s

/-- The trust-region step predicate is equivalent to positivity of the radius and
the Newton quadratic model comparison on the closed ball. -/
theorem isStep_iff (J : H → ℝ) (f s : H) (Δ : ℝ) :
    IsStep J f s Δ ↔
      0 < Δ ∧ IsMinOn (Newton.quadraticModel J f) (Metric.closedBall (0 : H) Δ) s :=
  Iff.rfl

/-- The trust-region Newton update subtracts the regularized Newton solve from the
current iterate `f` when the shifted Hessian is well-posed. -/
@[expose] def nextIterate (J : H → ℝ) (f : H) (γ : ℝ)
    (hReg : Function.WellPosed (RegularizedNewton.shiftedHessian J f γ)) : H :=
  f - RegularizedNewton.solve J f γ hReg

/-- The next iterate equals the current iterate minus the regularized Newton solve. -/
theorem nextIterate_def (J : H → ℝ) (f : H) (γ : ℝ)
    (hReg : Function.WellPosed (RegularizedNewton.shiftedHessian J f γ)) :
    nextIterate J f γ hReg = f - RegularizedNewton.solve J f γ hReg :=
  rfl

/-- A trust-region Newton update subtracts the candidate step `s` from `f`, requires
`s` to solve the shifted Hessian equation with the gradient at `f` as right-hand side,
and imposes multiplier activity at radius `Δ`. -/
@[expose] def IsNextIterate (J : H → ℝ) (f fNext s : H) (Δ γ : ℝ) : Prop :=
  fNext = f - s ∧
    RegularizedNewton.shiftedHessian J f γ s = gradient J f ∧
    IsMultiplierActive s Δ γ

/-- Trust-region update satisfaction is equivalent to the subtraction equation,
the shifted Hessian equation, and multiplier activity. -/
theorem isNextIterate_iff (J : H → ℝ) (f fNext s : H) (Δ γ : ℝ) :
    IsNextIterate J f fNext s Δ γ ↔
      fNext = f - s ∧
        RegularizedNewton.shiftedHessian J f γ s = gradient J f ∧
        IsMultiplierActive s Δ γ :=
  Iff.rfl

namespace IsNextIterate

/-- A trust-region next iterate equals the current iterate minus the step. -/
theorem eq_sub {J : H → ℝ} {f fNext s : H} {Δ γ : ℝ}
    (hNext : IsNextIterate J f fNext s Δ γ) : fNext = f - s :=
  hNext.1

/-- The step in a trust-region update solves the shifted Hessian equation with the
gradient as right-hand side. -/
theorem regularizedEquation {J : H → ℝ} {f fNext s : H} {Δ γ : ℝ}
    (hNext : IsNextIterate J f fNext s Δ γ) :
    RegularizedNewton.shiftedHessian J f γ s = gradient J f :=
  hNext.2.1

/-- The multiplier in a trust-region update satisfies the activity condition for
the step and radius. -/
theorem activity {J : H → ℝ} {f fNext s : H} {Δ γ : ℝ}
    (hNext : IsNextIterate J f fNext s Δ γ) : IsMultiplierActive s Δ γ :=
  hNext.2.2

end IsNextIterate

/-- The current iterate minus the constructed next iterate recovers the regularized Newton solve. -/
theorem sub_nextIterate (J : H → ℝ) (f : H) (γ : ℝ)
    (hReg : Function.WellPosed (RegularizedNewton.shiftedHessian J f γ)) :
    f - nextIterate J f γ hReg = RegularizedNewton.solve J f γ hReg := by
  rw [nextIterate_def]
  simp

/-- The shifted Hessian applied to the current iterate minus the constructed next
iterate recovers the gradient at the current iterate. -/
theorem regularizedEquation_nextIterate (J : H → ℝ) (f : H) (γ : ℝ)
    (hReg : Function.WellPosed (RegularizedNewton.shiftedHessian J f γ)) :
    RegularizedNewton.shiftedHessian J f γ (f - nextIterate J f γ hReg) =
      gradient J f := by
  simpa [sub_nextIterate] using RegularizedNewton.shiftedHessian_solve J f γ hReg

/-- The constructed next iterate and regularized Newton solve satisfy the
trust-region update exactly when the multiplier is active for that solve. -/
theorem nextIterate_spec (J : H → ℝ) (f : H) (Δ γ : ℝ)
    (hReg : Function.WellPosed (RegularizedNewton.shiftedHessian J f γ)) :
    IsNextIterate J f (nextIterate J f γ hReg) (RegularizedNewton.solve J f γ hReg) Δ γ ↔
      IsMultiplierActive (RegularizedNewton.solve J f γ hReg) Δ γ := by
  constructor
  · intro hNext
    exact hNext.activity
  · intro hActivity
    refine ⟨?_, ?_, hActivity⟩
    · rw [nextIterate_def]
    · exact RegularizedNewton.shiftedHessian_solve J f γ hReg

end Newton.TrustRegion
