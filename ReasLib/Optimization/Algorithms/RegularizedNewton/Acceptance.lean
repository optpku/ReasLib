/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Acceptance tests for regularized Newton steps

At a fixed point `x`, a regularization parameter `M` passes the model test
when the objective at the trial point `T_M(x)` is at most the model value.
The admissible accepted parameters are those that also lie in the closed
interval `[L₀, 2L]`. The membership lemmas express both sets as inequalities.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 4.
-/

public section

universe u

variable {X : Type u}

namespace RegularizedNewton

variable (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
variable (L0 L : ℝ) (x : X)

/-- The core acceptance set at a current point `x`: a parameter `M` belongs to
`acceptingParameters f stepMap modelValue x` exactly when the trial point `T_M(x)` satisfies the
acceptance inequality `f (T_M(x)) ≤ \tilde f_M(x)`. -/
@[expose] def acceptingParameters
    : Set ℝ :=
  { M | f (stepMap M x) ≤ modelValue M x }

/-- Membership in `acceptingParameters` is exactly the regularized-Newton acceptance inequality at
the current point. -/
@[simp] theorem mem_acceptingParameters_iff
    (M : ℝ) :
    M ∈ acceptingParameters f stepMap modelValue x ↔
      f (stepMap M x) ≤ modelValue M x :=
  Iff.rfl

/-- The accepted regularized-Newton parameters at `x` are the admissible
parameters `M ∈ [L₀, 2L]` that satisfy the acceptance inequality
`f (T_M(x)) ≤ \tilde f_M(x)`. -/
@[expose] def acceptedParameters
    : Set ℝ :=
  Set.Icc L0 (2 * L) ∩ acceptingParameters f stepMap modelValue x

/-- Membership in `acceptedParameters` recovers the closed interval condition together with the
acceptance inequality. -/
@[simp] theorem mem_acceptedParameters_iff
    (M : ℝ) :
    M ∈ acceptedParameters f stepMap modelValue L0 L x ↔
      M ∈ Set.Icc L0 (2 * L) ∧ f (stepMap M x) ≤ modelValue M x :=
  Iff.rfl

/-- An admissible parameter belongs to `acceptedParameters` as soon as it satisfies the
regularized-Newton acceptance inequality at the same current point. -/
theorem mem_acceptedParameters_of_mem_Icc_of_le_modelValue
    {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {L0 L : ℝ} (x : X) (M : ℝ)
    (hMmem : M ∈ Set.Icc L0 (2 * L))
    (haccept : f (stepMap M x) ≤ modelValue M x) :
    M ∈ acceptedParameters f stepMap modelValue L0 L x :=
  (mem_acceptedParameters_iff f stepMap modelValue L0 L x M).2 ⟨hMmem, haccept⟩

end RegularizedNewton
