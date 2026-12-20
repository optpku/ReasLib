/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.GeometricRate
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs

/-!
# Geometric bounds for objective gaps

For a fixed-parameter objective, contraction of the gaps above its infimum by
`1 - √qf` gives a geometric bound with coefficient twice the initial gap.
If the infimum is nonnegative, the module bounds each gap by twice the
initial objective value times `exp (-√qf * j)`.
-/

public section

namespace HasGeometricRateOfConvergence

universe u

variable {α : Type u}
  (f : ℝ → α → ℝ) (tk optimalValue : ℝ) (x : ℕ → α) {qf : ℝ}
  (hqf : qf ∈ Set.Ioc (0 : ℝ) 1)
  (hoptimal : IsGLB (Set.range (f tk)) optimalValue)
  (hstep : ∀ j : ℕ, f tk (x (j + 1)) - optimalValue ≤
    (1 - Real.sqrt qf) * (f tk (x j) - optimalValue))

include hqf hoptimal hstep

/-- If `optimalValue` is the exact infimum of the fixed-parameter objective `f tk` and the
objective gaps along `x` satisfy a one-step contraction with factor `1 - Real.sqrt qf`,
where `qf ∈ (0, 1]`, then the gaps have that geometric rate with coefficient twice the
initial gap. -/
theorem of_objective_gap_step :
    HasGeometricRateOfConvergence (fun j : ℕ ↦ f tk (x j) - optimalValue)
      (Real.sqrt qf) (2 * (f tk (x 0) - optimalValue)) := by
  have hgap0 : 0 ≤ f tk (x 0) - optimalValue :=
    sub_nonneg_of_le (hoptimal.1 ⟨x 0, rfl⟩)
  apply of_step_bound (Real.sqrt_le_one.mpr hqf.2) _ hstep
  rw [two_mul]
  exact le_add_of_nonneg_right hgap0

/-- If the gaps above the exact infimum of `f tk` contract at each step by
`1 - Real.sqrt qf` with `qf ∈ (0, 1]`, and the infimum is nonnegative, then each gap
is bounded by `exp (-√qf * j)` times twice the initial objective value. -/
theorem objective_gap_le_exp_of_infimum_nonneg
    (hoptimal_nonneg : 0 ≤ optimalValue) :
    ∀ j : ℕ,
      f tk (x j) - optimalValue ≤ (2 * f tk (x 0)) * Real.exp (-(Real.sqrt qf * (j : ℝ))) := by
  intro j
  have hgap0 : 0 ≤ f tk (x 0) - optimalValue :=
    sub_nonneg_of_le (hoptimal.1 ⟨x 0, rfl⟩)
  have hgap := exp_bound (of_objective_gap_step f tk optimalValue x hqf hoptimal hstep)
    (mul_nonneg zero_le_two hgap0) (Real.sqrt_pos.mpr hqf.1) (Real.sqrt_le_one.mpr hqf.2) j
  have hcoeff : 2 * (f tk (x 0) - optimalValue) ≤ 2 * f tk (x 0) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hoptimal_nonneg) zero_le_two
  exact hgap.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)

end HasGeometricRateOfConvergence
