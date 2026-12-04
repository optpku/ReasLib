/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Watchdog line search

A watchdog run uses a criterion to choose between standard and relaxed
line search for the next stage. After a trial, the penalty comparison
determines whether to advance the reference index. The watchdog window
allows the trial to become the next iterate while the window test holds.
When the window expires, the run returns to the candidate reference
iterate and resets the stored index.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

public section

noncomputable section

variable {n : ℕ}

/-- A watchdog line search uses either the standard mode or the relaxed mode. -/
inductive WatchdogLineSearchType
  | standard
  | relaxed
  deriving DecidableEq, Repr

namespace Watchdog

/-- The next search mode is relaxed if the relaxed criterion holds and standard otherwise. -/
@[expose] noncomputable def nextLineSearchType
    (relaxedCriterion : Prop) : WatchdogLineSearchType := by
  classical
  exact if relaxedCriterion then .relaxed else .standard

/-- If the relaxed criterion holds, then the next line-search type is `relaxed`. -/
theorem nextLineSearchType_eq_relaxed
    {relaxedCriterion : Prop} (hrelaxed : relaxedCriterion) :
    nextLineSearchType relaxedCriterion = WatchdogLineSearchType.relaxed := by
  classical
  simp [nextLineSearchType, hrelaxed]

/-- If the relaxed criterion fails, then the next line-search type is `standard`. -/
theorem nextLineSearchType_eq_standard
    {relaxedCriterion : Prop} (hstandard : ¬ relaxedCriterion) :
    nextLineSearchType relaxedCriterion = WatchdogLineSearchType.standard := by
  classical
  simp [nextLineSearchType, hstandard]

/-- The trial point from the current iterate `x`, direction `d`, and step size `α` is
`x + α • d`. -/
@[expose] def trialPoint
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + α • d

/-- The trial point is the current iterate plus the direction scaled by the step size. -/
theorem trialPoint_eq
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    trialPoint x d α = x + α • d := rfl

/-- The candidate watchdog index is `k + 1` if the trial penalty is at most the penalty
at the current stored iterate. Otherwise it is the current stored index `l`. -/
@[expose] noncomputable def candidateIndex
    (penaltyFunction : EuclideanSpace ℝ (Fin n) → ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (l k : ℕ) (trialPoint : EuclideanSpace ℝ (Fin n)) : ℕ :=
  if penaltyFunction trialPoint ≤ penaltyFunction (iterate l) then k + 1 else l

/-- The candidate index advances to `k + 1` when the trial penalty is at most the
stored penalty, including ties, and stays at `l` otherwise. -/
theorem candidateIndex_eq
    (penaltyFunction : EuclideanSpace ℝ (Fin n) → ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (l k : ℕ) (trialPoint : EuclideanSpace ℝ (Fin n)) :
    candidateIndex penaltyFunction iterate l k trialPoint =
      if penaltyFunction trialPoint ≤ penaltyFunction (iterate l) then k + 1 else l := rfl

/-- The next iterate is the trial point while `k < candidateIndex + watchdogWindow`
and the iterate at the candidate index otherwise. -/
@[expose] def nextIterate
    (iterate : ℕ → EuclideanSpace ℝ (Fin n)) (trialPoint : EuclideanSpace ℝ (Fin n))
    (candidateIndex watchdogWindow k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k < candidateIndex + watchdogWindow then trialPoint else iterate candidateIndex

/-- The window test determines whether the next iterate keeps the trial point or
returns to the iterate at the candidate index. -/
theorem nextIterate_eq
    (iterate : ℕ → EuclideanSpace ℝ (Fin n)) (trialPoint : EuclideanSpace ℝ (Fin n))
    (candidateIndex watchdogWindow k : ℕ) :
    nextIterate iterate trialPoint candidateIndex watchdogWindow k =
      if k < candidateIndex + watchdogWindow then trialPoint else iterate candidateIndex := rfl

/-- The next stored index is the candidate index while `k < candidateIndex + watchdogWindow`
and `k + 1` otherwise. -/
@[expose] def nextIndex
    (candidateIndex watchdogWindow k : ℕ) : ℕ :=
  if k < candidateIndex + watchdogWindow then candidateIndex else k + 1

/-- The window test determines whether the next stored index keeps the candidate
index or resets to `k + 1`. -/
theorem nextIndex_eq
    (candidateIndex watchdogWindow k : ℕ) :
    nextIndex candidateIndex watchdogWindow k =
      if k < candidateIndex + watchdogWindow then candidateIndex else k + 1 := rfl

end Watchdog

/-- A one-based watchdog line-search run in `ℝⁿ` records a penalty function, an initial
point, and a positive watchdog window. At stage one the search is standard and the stored index
is one. At each positive stage the recorded search accepts a positive step `α` along `d` from
`x`, giving the trial point `x + α • d`. The relaxed criterion selects the next search mode.
The candidate index advances to `k + 1` if the trial penalty is at most the penalty at the
current stored iterate. Otherwise the candidate is the current stored index. If
`k < candidateIndex + watchdogWindow`, the run keeps the trial and stores the candidate index.
Otherwise it returns to the iterate at the candidate index and stores `k + 1`. The termination
criterion records the convergence test at each stage. -/
structure WatchdogMethod (n : ℕ) where
  penaltyFunction : EuclideanSpace ℝ (Fin n) → ℝ
  lineSearch (searchType : WatchdogLineSearchType)
      (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop
  relaxedCriterion : ℕ → Prop
  terminationCriterion : ℕ → Prop
  watchdogWindow : ℕ
  initialPoint : EuclideanSpace ℝ (Fin n)
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  trialIterate : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  lineSearchType : ℕ → WatchdogLineSearchType
  watchdogIndex : ℕ → ℕ
  candidateWatchdogIndex : ℕ → ℕ
  watchdogWindow_pos : 0 < watchdogWindow
  iterate_one : iterate 1 = initialPoint
  lineSearchType_one : lineSearchType 1 = WatchdogLineSearchType.standard
  watchdogIndex_one : watchdogIndex 1 = 1
  stepSize_pos (k : ℕ) (hk : 1 ≤ k) : 0 < stepSize k
  lineSearch_spec (k : ℕ) (hk : 1 ≤ k) :
    lineSearch (lineSearchType k) (iterate k) (direction k) (stepSize k)
  trialIterate_eq (k : ℕ) (hk : 1 ≤ k) :
    trialIterate k = Watchdog.trialPoint (iterate k) (direction k) (stepSize k)
  lineSearchType_succ_relaxed (k : ℕ) (hk : 1 ≤ k) (hrelaxed : relaxedCriterion k) :
    lineSearchType (k + 1) = WatchdogLineSearchType.relaxed
  lineSearchType_succ_standard (k : ℕ) (hk : 1 ≤ k) (hstandard : ¬ relaxedCriterion k) :
    lineSearchType (k + 1) = WatchdogLineSearchType.standard
  candidateWatchdogIndex_eq (k : ℕ) (hk : 1 ≤ k) :
    candidateWatchdogIndex k =
      Watchdog.candidateIndex
        penaltyFunction
        iterate
        (watchdogIndex k)
        k
        (trialIterate k)
  iterate_succ_eq (k : ℕ) (hk : 1 ≤ k) :
    iterate (k + 1) =
      Watchdog.nextIterate
        iterate
        (trialIterate k)
        (candidateWatchdogIndex k)
        watchdogWindow
        k
  watchdogIndex_succ_eq (k : ℕ) (hk : 1 ≤ k) :
    watchdogIndex (k + 1) =
      Watchdog.nextIndex
        (candidateWatchdogIndex k)
        watchdogWindow
        k

/-- Applies a different stopping test `criterion` to the same recorded watchdog run. -/
@[expose]
def WatchdogMethod.withTerminationCriterion (run : WatchdogMethod n) (stop : ℕ → Prop) : WatchdogMethod n :=
  { run with terminationCriterion := stop }

namespace WatchdogMethod

/-- The recorded iterate sequence of a watchdog line-search run. -/
@[expose] def iterateAt (method : WatchdogMethod n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  method.iterate

/-- The recorded trial point at stage `k` is `method.trialIterate k`. -/
@[expose] def trialPointAt
    (method : WatchdogMethod n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  method.trialIterate k

/-- The stored watchdog iterate at stage `k` is the iterate indexed by the current watchdog
index `l`. -/
@[expose] def storedIterateAt
    (method : WatchdogMethod n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  method.iterate (method.watchdogIndex k)

/-- The recorded line-search acceptance test at stage `k` uses the current line-search
type, iterate, direction, and step size. -/
@[expose] def lineSearchAcceptedAt
    (method : WatchdogMethod n) (k : ℕ) : Prop :=
  method.lineSearch
    (method.lineSearchType k)
    (method.iterate k)
    (method.direction k)
    (method.stepSize k)

/-- The stopping test at stage `k` is the recorded convergence criterion. -/
@[expose] def terminatedAt
    (method : WatchdogMethod n) (k : ℕ) : Prop :=
  method.terminationCriterion k

/-- If `k ≥ 1`, the recorded trial point is `x_k + α_k d_k`. -/
theorem trialPointAt_eq
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.trialPointAt k =
      Watchdog.trialPoint (method.iterate k) (method.direction k) (method.stepSize k) :=
  method.trialIterate_eq k hk

/-- Unfolding `method.storedIterateAt k` gives the iterate `x_l` at the current watchdog
index `l = method.watchdogIndex k`. -/
theorem storedIterateAt_eq
    (method : WatchdogMethod n) (k : ℕ) :
    method.storedIterateAt k = method.iterate (method.watchdogIndex k) := rfl

/-- Unfolding `method.lineSearchAcceptedAt k` gives the recorded line-search acceptance
test. -/
theorem lineSearchAcceptedAt_iff
    (method : WatchdogMethod n) (k : ℕ) :
    method.lineSearchAcceptedAt k ↔
      method.lineSearch
        (method.lineSearchType k)
        (method.iterate k)
        (method.direction k)
        (method.stepSize k) := Iff.rfl

/-- If `k ≥ 1`, the recorded line search accepts the current step size `α_k` using the
current line-search type. -/
theorem lineSearchAt
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.lineSearchAcceptedAt k :=
  method.lineSearch_spec k hk

/-- If `k ≥ 1`, the relaxed criterion at stage `k` determines the next search mode. -/
theorem lineSearchType_succ_eq
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.lineSearchType (k + 1) =
      Watchdog.nextLineSearchType (method.relaxedCriterion k) := by
  by_cases hrelaxed : method.relaxedCriterion k
  · rw [method.lineSearchType_succ_relaxed k hk hrelaxed]
    exact (Watchdog.nextLineSearchType_eq_relaxed hrelaxed).symm
  · rw [method.lineSearchType_succ_standard k hk hrelaxed]
    exact (Watchdog.nextLineSearchType_eq_standard hrelaxed).symm

/-- If `k ≥ 1` and the relaxed criterion holds at stage `k`, the next search mode is
relaxed. -/
theorem lineSearchType_succ_eq_relaxed
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hrelaxed : method.relaxedCriterion k) :
    method.lineSearchType (k + 1) = WatchdogLineSearchType.relaxed :=
  method.lineSearchType_succ_relaxed k hk hrelaxed

/-- If `k ≥ 1` and the relaxed criterion fails at stage `k`, the next search mode is
standard. -/
theorem lineSearchType_succ_eq_standard
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hstandard : ¬ method.relaxedCriterion k) :
    method.lineSearchType (k + 1) = WatchdogLineSearchType.standard :=
  method.lineSearchType_succ_standard k hk hstandard

/-- If `k ≥ 1`, the watchdog-index update is given by the penalty comparison with the
current stored watchdog iterate. -/
theorem candidateWatchdogIndexAt_eq
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.candidateWatchdogIndex k =
      Watchdog.candidateIndex
        method.penaltyFunction
        method.iterate
        (method.watchdogIndex k)
        k
        (method.trialPointAt k) :=
  method.candidateWatchdogIndex_eq k hk

/-- If `k ≥ 1`, a trial penalty at most the stored penalty selects `k + 1` as the
candidate index. A larger trial penalty keeps the current stored index. -/
theorem candidateWatchdogIndexAt_eq_ite
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.candidateWatchdogIndex k =
      if method.penaltyFunction (method.trialPointAt k) ≤
          method.penaltyFunction (method.storedIterateAt k) then
        k + 1
      else
        method.watchdogIndex k := by
  by_cases hpenalty :
      method.penaltyFunction (method.trialPointAt k) ≤
        method.penaltyFunction (method.iterate (method.watchdogIndex k))
  · simp only [method.candidateWatchdogIndexAt_eq k hk, Watchdog.candidateIndex_eq,
      WatchdogMethod.storedIterateAt, if_pos hpenalty]
  · simp only [method.candidateWatchdogIndexAt_eq k hk, Watchdog.candidateIndex_eq,
      WatchdogMethod.storedIterateAt, if_neg hpenalty]

/-- If `k ≥ 1` and the penalty test succeeds, then the candidate watchdog index is
updated to `k + 1`. -/
theorem candidateWatchdogIndex_eq_succ_of_penalty_le
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hpenalty :
      method.penaltyFunction (method.trialPointAt k) ≤
        method.penaltyFunction (method.storedIterateAt k)) :
    method.candidateWatchdogIndex k = k + 1 := by
  rw [method.candidateWatchdogIndexAt_eq_ite k hk]
  simp [hpenalty]

/-- If `k ≥ 1` and the penalty test fails, then the current watchdog index is kept. -/
theorem candidateWatchdogIndex_eq_watchdogIndex_of_not_penalty_le
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hpenalty :
      ¬ method.penaltyFunction (method.trialPointAt k) ≤
        method.penaltyFunction (method.storedIterateAt k)) :
    method.candidateWatchdogIndex k = method.watchdogIndex k := by
  rw [method.candidateWatchdogIndexAt_eq_ite k hk]
  simp [hpenalty]

/-- If `k ≥ 1`, the next iterate is given by the watchdog window update on the recorded
trial point and candidate index. -/
theorem iterate_succ_eq_nextIterate
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.iterate (k + 1) =
      Watchdog.nextIterate
        method.iterate
        (method.trialPointAt k)
        (method.candidateWatchdogIndex k)
        method.watchdogWindow
        k :=
  method.iterate_succ_eq k hk

/-- If `k ≥ 1`, the next iterate is the trial point while
`k < candidateWatchdogIndex k + watchdogWindow` and the iterate at the candidate index otherwise. -/
theorem iterate_succ_eq_ite
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.iterate (k + 1) =
      if k < method.candidateWatchdogIndex k + method.watchdogWindow then
        method.trialPointAt k
      else
        method.iterate (method.candidateWatchdogIndex k) := by
  rw [method.iterate_succ_eq_nextIterate k hk, Watchdog.nextIterate_eq]

/-- If `k ≥ 1` and the watchdog window has not expired, then the next iterate keeps the
trial point. -/
theorem iterate_succ_eq_trialPointAt_of_lt_watchdogWindow
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.iterate (k + 1) = method.trialPointAt k := by
  rw [method.iterate_succ_eq_ite k hk]
  simp [hwindow]

/-- If `k ≥ 1`, the next stored index is the candidate index while
`k < candidateWatchdogIndex k + watchdogWindow` and `k + 1` otherwise. -/
theorem watchdogIndex_succ_eq_ite
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.watchdogIndex (k + 1) =
      if k < method.candidateWatchdogIndex k + method.watchdogWindow then
        method.candidateWatchdogIndex k
      else
        k + 1 := by
  rw [method.watchdogIndex_succ_eq k hk, Watchdog.nextIndex_eq]

/-- If `k ≥ 1` and the watchdog window has not expired, the next stored index is the
candidate index. -/
theorem watchdogIndex_succ_eq_candidateWatchdogIndex_of_lt_watchdogWindow
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.watchdogIndex (k + 1) = method.candidateWatchdogIndex k := by
  rw [method.watchdogIndex_succ_eq_ite k hk]
  simp [hwindow]

/-- If `k ≥ 1` and the watchdog window has expired, then the next iterate resets to the
stored watchdog iterate indexed by the candidate. -/
theorem iterate_succ_eq_iterate_candidateWatchdogIndex_of_not_lt_watchdogWindow
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : ¬ k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.iterate (k + 1) = method.iterate (method.candidateWatchdogIndex k) := by
  rw [method.iterate_succ_eq_ite k hk]
  simp [hwindow]

/-- If `k ≥ 1` and the watchdog window has expired, then the watchdog index resets to
`k + 1`. -/
theorem watchdogIndex_succ_eq_succ_of_not_lt_watchdogWindow
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : ¬ k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.watchdogIndex (k + 1) = k + 1 := by
  rw [method.watchdogIndex_succ_eq_ite k hk]
  simp [hwindow]

/-- Unfolding `method.terminatedAt k` gives the recorded convergence test. -/
theorem terminatedAt_iff
    (method : WatchdogMethod n) (k : ℕ) :
    method.terminatedAt k ↔ method.terminationCriterion k := Iff.rfl

end WatchdogMethod
