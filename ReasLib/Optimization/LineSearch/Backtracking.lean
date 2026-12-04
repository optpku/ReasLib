/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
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
