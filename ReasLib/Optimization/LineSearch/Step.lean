/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.LineSearch.Profile

/-!
# Exact and inexact line-search steps

A line-search step has positive length and strictly reduces the objective
from its value at zero. An exact step additionally minimizes the profile
over positive lengths, while an inexact step satisfies a supplied acceptance
predicate. A separate exactness predicate permits zero and minimizes over
the nonnegative ray. Every strictly decreasing exact step also satisfies
this nonnegative-ray predicate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

universe u

variable {E : Type u}

/-- A line-search step from `x` along the
direction `d` is a step size `α` whose one-dimensional objective value strictly
decreases from `α = 0` to `α`. -/
class IsLineSearchStep [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) : Prop where
  step_pos : 0 < α
  strictDescent : LineSearch.profile f x d α < LineSearch.profile f x d 0

/-- A line-search step is exactly a positive parameter that strictly decreases the profile
from its value at zero. -/
theorem isLineSearchStep_iff [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    IsLineSearchStep f x d α ↔
      0 < α ∧ LineSearch.profile f x d α < LineSearch.profile f x d 0 := by
  constructor
  · intro hStep
    exact ⟨hStep.step_pos, hStep.strictDescent⟩
  · rintro ⟨hα, hdesc⟩
    exact ⟨hα, hdesc⟩

/-- An exact line-search step from `x`
along `d` is a step size `α` at which `LineSearch.profile f x d`
attains its minimum on `Set.Ioi 0`, while still being a genuine line-search
step with strict descent from `α = 0`. -/
class IsExactLineSearchStep [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) : Prop where
  toIsLineSearchStep : IsLineSearchStep f x d α
  isMinOn : IsMinOn (LineSearch.profile f x d) (Set.Ioi (0 : ℝ)) α

/-- Every exact line-search step is, in particular, a line-search step. -/
instance isLineSearchStepOfIsExactLineSearchStep [Add E] [SMul ℝ E]
    {f : E → ℝ} {x d : E} {α : ℝ} [hExact : IsExactLineSearchStep f x d α] :
    IsLineSearchStep f x d α :=
  hExact.toIsLineSearchStep

/-- An exact line-search step is exactly a line-search step that minimizes the profile over
positive parameters. -/
theorem isExactLineSearchStep_iff [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    IsExactLineSearchStep f x d α ↔
      IsLineSearchStep f x d α ∧ IsMinOn (LineSearch.profile f x d) (Set.Ioi (0 : ℝ)) α := by
  constructor
  · intro hStep
    exact ⟨hStep.toIsLineSearchStep, hStep.isMinOn⟩
  · rintro ⟨hStep, hMin⟩
    exact ⟨hStep, hMin⟩

section NonnegativeRay

variable [Add E] [SMul ℝ E]

/-- An exact line-search step on the nonnegative ray has a parameter in `Set.Ici 0`
at which the line-search profile from `x` along `d` attains its minimum. -/
class IsExactLineSearchStepOnNonnegativeRay (f : E → ℝ) (x d : E) (αk : ℝ) : Prop where
  mem_Ici : αk ∈ Set.Ici 0
  isMinOn : IsMinOn (LineSearch.profile f x d) (Set.Ici 0) αk

/-- An exact step on the positive ray also minimizes on the nonnegative ray,
since it strictly improves on the profile value at zero. -/
theorem IsExactLineSearchStep.toIsExactLineSearchStepOnNonnegativeRay
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStep f x d αk) :
    IsExactLineSearchStepOnNonnegativeRay f x d αk := by
  refine ⟨le_of_lt h.toIsLineSearchStep.step_pos, ?_⟩
  refine isMinOn_iff.mpr ?_
  intro α hα
  have hα0 : 0 ≤ α := hα
  rcases lt_or_eq_of_le hα0 with hα' | rfl
  · exact (isMinOn_iff.mp h.isMinOn) α hα'
  · exact le_of_lt h.toIsLineSearchStep.strictDescent

/-- A positive-ray exact step with strict descent from zero is exact on the nonnegative ray. -/
instance isExactLineSearchStepOnNonnegativeRayOfIsExactLineSearchStep
    {f : E → ℝ} {x d : E} {αk : ℝ} [h : IsExactLineSearchStep f x d αk] :
    IsExactLineSearchStepOnNonnegativeRay f x d αk :=
  h.toIsExactLineSearchStepOnNonnegativeRay

/-- A step is exact on the nonnegative ray if and only if its parameter is nonnegative
and its profile value is at most the value at every nonnegative parameter. -/
theorem isExactLineSearchStepOnNonnegativeRay_iff
    (f : E → ℝ) (x d : E) (αk : ℝ) :
    IsExactLineSearchStepOnNonnegativeRay f x d αk ↔
      0 ≤ αk ∧
        ∀ ⦃α : ℝ⦄, 0 ≤ α →
          LineSearch.profile f x d αk ≤ LineSearch.profile f x d α := by
  constructor
  · intro h
    refine ⟨by simpa [Set.mem_Ici] using h.mem_Ici, ?_⟩
    intro α hα
    exact (isMinOn_iff.mp h.isMinOn) α (by simpa [Set.mem_Ici] using hα)
  · rintro ⟨hαk, hmin⟩
    refine ⟨by simpa [Set.mem_Ici] using hαk, ?_⟩
    exact isMinOn_iff.mpr (fun α hα ↦ hmin (by simpa [Set.mem_Ici] using hα))

/-- An exact line-search step on the nonnegative ray has a nonnegative parameter. -/
theorem IsExactLineSearchStepOnNonnegativeRay.nonneg
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x d αk) :
    0 ≤ αk :=
  by simpa [Set.mem_Ici] using h.mem_Ici

/-- The profile value at a nonnegative-ray exact step is at most its value
at any nonnegative parameter. -/
theorem IsExactLineSearchStepOnNonnegativeRay.optimal
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x d αk) {α : ℝ} (hα : 0 ≤ α) :
    LineSearch.profile f x d αk ≤ LineSearch.profile f x d α :=
  (isMinOn_iff.mp h.isMinOn) α (by simpa [Set.mem_Ici] using hα)

/-- The profile value at a nonnegative-ray exact step is at most its value at zero. -/
theorem lineSearchObjective_le_zero_of_isExactLineSearchStepOnNonnegativeRay
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x d αk) :
    LineSearch.profile f x d αk ≤ LineSearch.profile f x d 0 :=
  h.optimal (by simp)

end NonnegativeRay

/-- An inexact line-search step from `x`
along `d` is a positive step size `α` whose achieved descent amount is accepted
by a user-supplied predicate `acceptable`, after requiring actual strict descent
from `α = 0`. -/
class IsInexactLineSearchStep [Add E] [SMul ℝ E] (acceptable : ℝ → Prop) (f : E → ℝ)
    (x d : E) (α : ℝ) : Prop extends IsLineSearchStep f x d α where
  acceptedDescent : acceptable (LineSearch.profile f x d 0 - LineSearch.profile f x d α)

/-- Every inexact line-search step is, in particular, a line-search step. -/
theorem IsInexactLineSearchStep.isLineSearchStep [Add E] [SMul ℝ E]
    {acceptable : ℝ → Prop} {f : E → ℝ} {x d : E} {α : ℝ}
    (hInexact : IsInexactLineSearchStep acceptable f x d α) :
    IsLineSearchStep f x d α :=
  hInexact.toIsLineSearchStep

/-- An inexact line-search step is exactly a line-search step for which the acceptance test
holds on the difference between the profile value at zero and the value at the step. -/
theorem isInexactLineSearchStep_iff [Add E] [SMul ℝ E]
    (acceptable : ℝ → Prop) (f : E → ℝ) (x d : E) (α : ℝ) :
    IsInexactLineSearchStep acceptable f x d α ↔
      IsLineSearchStep f x d α ∧
        acceptable (LineSearch.profile f x d 0 - LineSearch.profile f x d α) := by
  constructor
  · intro hStep
    exact ⟨hStep.toIsLineSearchStep, hStep.acceptedDescent⟩
  · rintro ⟨hStep, hAccept⟩
    exact { toIsLineSearchStep := hStep, acceptedDescent := hAccept }
