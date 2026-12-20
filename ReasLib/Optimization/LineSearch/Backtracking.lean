/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal

/-!
# Backtracking trial sequences

A backtracking trial sequence starts at the unit step and then strictly
decreases through positive lengths. An acceptance predicate selects its
least acceptable trial index, equivalently a trial that passes after all
earlier trials fail. The module gives geometric trial sequences and
sequences formed from recorded shrink factors, with the lower shrink
bound used after the list is exhausted.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

universe u

/-- A backtracking trial-step sequence starts from
`1`, stays positive, and strictly decreases at each backtracking step. -/
class IsBacktrackingStepSequence (α : ℕ → ℝ) : Prop where
  start : α 0 = 1
  step_pos (n : ℕ) : 0 < α n
  strictReduction (n : ℕ) : α (n + 1) < α n

/-- A backtracking trial-step sequence starts at one, remains positive, and strictly
decreases at each successor index. -/
theorem isBacktrackingStepSequence_iff (α : ℕ → ℝ) :
    IsBacktrackingStepSequence α ↔
      α 0 = 1 ∧
        (∀ n, 0 < α n) ∧
        (∀ n, α (n + 1) < α n) := by
  constructor
  · intro h
    exact ⟨h.start, h.step_pos, h.strictReduction⟩
  · rintro ⟨hStart, hPos, hReduction⟩
    exact ⟨hStart, hPos, hReduction⟩

namespace LineSearch

/-- The geometric sequence `n ↦ β ^ n` starts at one, stays positive, and strictly
decreases exactly when `0 < β < 1`. -/
theorem isBacktrackingStepSequence_pow_iff (β : ℝ) :
    IsBacktrackingStepSequence (fun n : ℕ ↦ β ^ n) ↔ 0 < β ∧ β < 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h.step_pos 1, by simpa using h.strictReduction 0⟩
  · rintro ⟨hβ_pos, hβ_lt_one⟩
    refine ⟨pow_zero β, pow_pos hβ_pos, ?_⟩
    intro n
    simpa only [pow_succ, mul_one] using
      mul_lt_mul_of_pos_left hβ_lt_one (pow_pos hβ_pos n)

end LineSearch

section

variable {E : Type u} [Add E] [SMul ℝ E]

/-- The `n`-th backtracking trial point along the search ray from `x` in direction `d`
with trial step sequence `α` is `x + α n • d`. -/
@[expose]
def backtrackingTrialPoint (x d : E) (α : ℕ → ℝ) (n : ℕ) : E :=
  x + α n • d

/-- Evaluating `backtrackingTrialPoint x d α` at `n` gives `x + α n • d`. -/
theorem backtrackingTrialPoint_apply (x d : E) (α : ℕ → ℝ) (n : ℕ) :
    backtrackingTrialPoint x d α n = x + α n • d :=
  rfl

/-- A successful backtracking line-search step consists
of a backtracking trial-step sequence together with the first index whose trial is
acceptable. -/
class IsBacktrackingLineSearchStep
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) : Prop extends
    IsBacktrackingStepSequence α where
  acceptedIndex_isLeast :
    IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m

-- The schedule alone does not determine the acceptance test, ray, or accepted index.
attribute [-instance] IsBacktrackingLineSearchStep.toIsBacktrackingStepSequence

/-- A successful backtracking step has a valid trial sequence and a least accepted
trial index. -/
theorem isBacktrackingLineSearchStep_iff
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) :
    IsBacktrackingLineSearchStep acceptable x d α m ↔
      IsBacktrackingStepSequence α ∧
        IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m := by
  constructor
  · intro h
    exact ⟨h.toIsBacktrackingStepSequence, h.acceptedIndex_isLeast⟩
  · rintro ⟨hSequence, hAccepted⟩
    exact
      { toIsBacktrackingStepSequence := hSequence
        acceptedIndex_isLeast := hAccepted }

namespace LineSearch

/-- An index is the least acceptable backtracking trial index exactly when its trial
passes the acceptance test and every earlier trial fails it. -/
theorem isLeast_backtrackingAccepts_iff
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) :
    IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m ↔
      acceptable (α m) (backtrackingTrialPoint x d α m) ∧
        ∀ n < m, ¬ acceptable (α n) (backtrackingTrialPoint x d α n) :=
  (minimal_iff_isLeast (s := {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)})).symm.trans
    minimal_iff_forall_lt

end LineSearch

namespace IsBacktrackingLineSearchStep

/-- The accepted backtracking trial is positive. -/
theorem acceptedStep_pos
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m : ℕ}
    (h : IsBacktrackingLineSearchStep acceptable x d α m) :
    0 < α m :=
  h.toIsBacktrackingStepSequence.step_pos m

/-- The accepted index of a backtracking line-search step satisfies the acceptability test. -/
theorem accepts
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m : ℕ}
    (h : IsBacktrackingLineSearchStep acceptable x d α m) :
    acceptable (α m) (backtrackingTrialPoint x d α m) :=
  h.acceptedIndex_isLeast.1

/-- No earlier trial than the accepted index satisfies the acceptability test. -/
theorem not_accepts_of_lt
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m n : ℕ}
    (h : IsBacktrackingLineSearchStep acceptable x d α m) (hn : n < m) :
    ¬ acceptable (α n) (backtrackingTrialPoint x d α n) :=
  ((LineSearch.isLeast_backtrackingAccepts_iff acceptable x d α m).1 h.acceptedIndex_isLeast).2 n hn

/-- Any acceptable trial index is at least the accepted index. -/
theorem le_of_accepts
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m n : ℕ}
    (h : IsBacktrackingLineSearchStep acceptable x d α m)
    (hn : acceptable (α n) (backtrackingTrialPoint x d α n)) :
    m ≤ n :=
  h.acceptedIndex_isLeast.2 hn

/-- The accepted index carried by `h` is the least accepted trial index. -/
theorem isLeastAcceptedIndex
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m : ℕ}
    (h : IsBacktrackingLineSearchStep acceptable x d α m) :
    IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m :=
  h.acceptedIndex_isLeast

end IsBacktrackingLineSearchStep

/-- A successful backtracking step is characterized by a valid backtracking sequence,
acceptance at the supplied index, and rejection at every earlier index. -/
theorem isBacktrackingLineSearchStep_iff_accepts_rejects
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) :
    IsBacktrackingLineSearchStep acceptable x d α m ↔
      IsBacktrackingStepSequence α ∧
        acceptable (α m) (backtrackingTrialPoint x d α m) ∧
        ∀ n < m, ¬ acceptable (α n) (backtrackingTrialPoint x d α n) := by
  constructor
  · intro h
    exact
      ⟨h.toIsBacktrackingStepSequence, h.accepts, fun n hn ↦ h.not_accepts_of_lt hn⟩
  · rintro ⟨hSequence, hAccepts, hRejectedBefore⟩
    refine (isBacktrackingLineSearchStep_iff acceptable x d α m).2 ?_
    exact
      ⟨hSequence, (LineSearch.isLeast_backtrackingAccepts_iff acceptable x d α m).2
        ⟨hAccepts, hRejectedBefore⟩⟩

end

/-- The backtracking trial-step sequence generated by the recorded shrink factors `ωs`,
starting from the full step `1` and continuing with the lower shrink bound `l` after the
recorded trace ends. -/
@[expose]
def backtrackingArmijoStepSizes (l : ℝ) : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], n + 1 => l * backtrackingArmijoStepSizes l [] n
  | ω :: ωs, n + 1 => ω * backtrackingArmijoStepSizes l ωs n

/-- The recorded Armijo backtracking trial sequence stays positive when every recorded
shrink factor lies in `[l, u]` and `l > 0`. -/
theorem backtrackingArmijoStepSizes_pos
    {l u : ℝ} (hl : 0 < l) {ωs : List ℝ}
    (hωs : ∀ ω ∈ ωs, ω ∈ Set.Icc l u) (n : ℕ) :
    0 < backtrackingArmijoStepSizes l ωs n := by
  induction n generalizing ωs with
  | zero =>
      simp [backtrackingArmijoStepSizes]
  | succ n ih =>
      cases ωs with
      | nil =>
          have hnil : ∀ ω ∈ ([] : List ℝ), ω ∈ Set.Icc l u := by
            intro ω hω
            cases hω
          simpa [backtrackingArmijoStepSizes] using
            mul_pos hl (ih hnil)
      | cons ω ωs =>
          have hω : 0 < ω := lt_of_lt_of_le hl (hωs ω (by simp)).1
          have htail : ∀ ω' ∈ ωs, ω' ∈ Set.Icc l u := fun ω' hω' ↦
            hωs ω' (by simp [hω'])
          simpa [backtrackingArmijoStepSizes] using
            mul_pos hω (ih htail)

/-- The recorded Armijo backtracking trial sequence strictly decreases when
`0 < l < u < 1` and every recorded shrink factor lies in `[l, u]`. -/
theorem backtrackingArmijoStepSizes_strictReduction
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u < 1) {ωs : List ℝ}
    (hωs : ∀ ω ∈ ωs, ω ∈ Set.Icc l u) (n : ℕ) :
    backtrackingArmijoStepSizes l ωs (n + 1) < backtrackingArmijoStepSizes l ωs n := by
  induction n generalizing ωs with
  | zero =>
      cases ωs with
      | nil =>
          simpa [backtrackingArmijoStepSizes] using lt_trans hlu hu
      | cons ω ωs =>
          have hω_lt_one : ω < 1 := lt_of_le_of_lt (hωs ω (by simp)).2 hu
          simpa [backtrackingArmijoStepSizes] using hω_lt_one
  | succ n ih =>
      cases ωs with
      | nil =>
          have hnil : ∀ ω ∈ ([] : List ℝ), ω ∈ Set.Icc l u := by
            intro ω hω
            cases hω
          simpa [backtrackingArmijoStepSizes] using
            mul_lt_mul_of_pos_left
              (ih hnil) hl
      | cons ω ωs =>
          have hω : 0 < ω := lt_of_lt_of_le hl (hωs ω (by simp)).1
          have htail : ∀ ω' ∈ ωs, ω' ∈ Set.Icc l u := fun ω' hω' ↦
            hωs ω' (by simp [hω'])
          simpa [backtrackingArmijoStepSizes] using
            mul_lt_mul_of_pos_left (ih htail) hω

/-- If `0 < l < u < 1` and each recorded shrink factor lies in `[l, u]`, the generated
trial sequence starts at one, stays positive, and strictly decreases. -/
theorem isBacktrackingStepSequence_backtrackingArmijoStepSizes
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u < 1) {ωs : List ℝ}
    (hωs : ∀ ω ∈ ωs, ω ∈ Set.Icc l u) :
    IsBacktrackingStepSequence (backtrackingArmijoStepSizes l ωs) := by
  refine
    { start := by simp [backtrackingArmijoStepSizes]
      step_pos := fun n ↦ backtrackingArmijoStepSizes_pos hl hωs n
      strictReduction := fun n ↦
        backtrackingArmijoStepSizes_strictReduction hl hlu hu hωs n }
