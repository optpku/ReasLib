/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.Order.Filter.Extr

/-!
# Exact line search on the positive ray

An exact step is a strictly positive length `τ` that minimizes the
one-dimensional profile of the objective along the search direction over
all positive lengths. An exact step schedule imposes this minimization
condition at each iterate with its own search direction.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

namespace LineSearch

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/-- A step size `τ` solves the line-search problem
`min_{σ > 0} J (f_v + σ • p_v)` when it is positive and minimizes the
line-search profile on the positive ray. -/
@[expose]
def IsExactStep (J : X → ℝ) (f_v p_v : X) (τ : ℝ) : Prop :=
  0 < τ ∧ IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ

/-- An exact line-search step is exactly a positive minimizer of the
profile on `Set.Ioi (0 : ℝ)`. -/
theorem isExactStep_iff {J : X → ℝ} {f_v p_v : X} {τ : ℝ} :
    IsExactStep J f_v p_v τ ↔
      0 < τ ∧ IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ :=
  Iff.rfl

/-- An exact line-search step is strictly positive. -/
theorem IsExactStep.pos {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    0 < τ :=
  hτ.1

/-- An exact line-search step belongs to the positive ray `Set.Ioi (0 : ℝ)`. -/
theorem IsExactStep.mem_Ioi {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    τ ∈ Set.Ioi (0 : ℝ) :=
  hτ.1

/-- At an exact line-search step, the profile attains its minimum over the positive ray. -/
theorem IsExactStep.isMinOn {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ :=
  hτ.2

/-- At each iterate `f v`, the step size `τ v` is positive and minimizes
`σ ↦ J (f v + σ • p v)` over the positive ray. -/
abbrev IsExactSchedule {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (J : H → ℝ) (f p : ℕ → H) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ,
    LineSearch.IsExactStep J (f v) (p v) (τ v)

end LineSearch
