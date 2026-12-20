/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.LineSearch.Profile

/-!
# Armijo sufficient decrease for projected steps

The line search evaluates the objective after applying the projection map
to each trial point. For a positive step and an Armijo coefficient in
`(0, 1)`, the acceptance test bounds the trial value by the value at
the projected base point plus the coefficient times the gradient pairing
with the displacement from the base point to the projected trial.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

namespace GradientProjection

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A projected trial step satisfies inexact sufficient decrease when `0 < τ`,
`0 < c₁`, `c₁ < 1`, and the line-search profile of `J ∘ P` at `τ` is at most
its value at zero plus `c₁ * inner ℝ (gradient J f_v) (P (f_v + τ • p_v) - f_v)`. -/
@[expose]
def SufficientDecrease
    (P : H → H) (J : H → ℝ) (f_v p_v : H) (τ c₁ : ℝ) : Prop :=
  0 < τ ∧
    0 < c₁ ∧
    c₁ < 1 ∧
    LineSearch.profile (J ∘ P) f_v p_v τ ≤
      LineSearch.profile (J ∘ P) f_v p_v 0 +
        c₁ * inner ℝ (gradient J f_v) (P (f_v + τ • p_v) - f_v)

/-- Projected sufficient decrease is equivalent to the strict bounds `0 < τ`,
`0 < c₁`, and `c₁ < 1` together with the endpoint inequality
`J (P (f_v + τ • p_v)) ≤ J (P f_v) + c₁ * inner ℝ
(gradient J f_v) (P (f_v + τ • p_v) - f_v)`. -/
theorem sufficientDecrease_iff
    (P : H → H) (J : H → ℝ) (f_v p_v : H) (τ c₁ : ℝ) :
    SufficientDecrease P J f_v p_v τ c₁ ↔
      0 < τ ∧
        0 < c₁ ∧
        c₁ < 1 ∧
        J (P (f_v + τ • p_v)) ≤
          J (P f_v) +
            c₁ * inner ℝ (gradient J f_v) (P (f_v + τ • p_v) - f_v) := by
  constructor
  · rintro ⟨hτ, hc₁, hc₁_lt, hle⟩
    refine ⟨hτ, hc₁, hc₁_lt, ?_⟩
    simpa [LineSearch.profile_apply, Function.comp, zero_smul, add_zero] using hle
  · rintro ⟨hτ, hc₁, hc₁_lt, hle⟩
    refine ⟨hτ, hc₁, hc₁_lt, ?_⟩
    simpa [LineSearch.profile_apply, Function.comp, zero_smul, add_zero] using hle

/-- A projected sufficient-decrease step has `0 < τ`, `0 < c₁`, and `c₁ < 1`. -/
theorem SufficientDecrease.bounds
    {P : H → H} {J : H → ℝ} {f_v p_v : H} {τ c₁ : ℝ}
    (h : SufficientDecrease P J f_v p_v τ c₁) :
    0 < τ ∧ 0 < c₁ ∧ c₁ < 1 :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- For a projected sufficient-decrease step, the objective at `P (f_v + τ • p_v)`
is at most `J (P f_v)` plus the projected Armijo correction
`c₁ * inner ℝ (gradient J f_v) (P (f_v + τ • p_v) - f_v)`. -/
theorem SufficientDecrease.le
    {P : H → H} {J : H → ℝ} {f_v p_v : H} {τ c₁ : ℝ}
    (h : SufficientDecrease P J f_v p_v τ c₁) :
    J (P (f_v + τ • p_v)) ≤
      J (P f_v) +
        c₁ * inner ℝ (gradient J f_v) (P (f_v + τ • p_v) - f_v) := by
  exact (sufficientDecrease_iff P J f_v p_v τ c₁).mp h |>.2.2.2

end GradientProjection
