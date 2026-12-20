/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Interval
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Forward–backward bracketing

The forward–backward search orients a signed trial step by comparing two
objective values. It then accepts strictly decreasing trials and multiplies
the signed step by a fixed factor after each acceptance. At the first failure,
the previous accepted point and the failed trial bound a closed interval.
Under the stated conditions the intervening accepted point certifies this
interval as a search bracket.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

noncomputable section

namespace LineSearch.ForwardBackward

/-- A strict forward–backward initialization keeps `α0` and `h0` if the trial
lowers `φ`. If the trial raises `φ`, it starts at `α0 + h0` with the reversed step `-h0`. -/
@[expose] def IsStart (φ : ℝ → ℝ) (α0 h0 α h : ℝ) : Prop :=
  (φ (α0 + h0) < φ α0 ∧ α = α0 ∧ h = h0) ∨
    (φ α0 < φ (α0 + h0) ∧ α = α0 + h0 ∧ h = -h0)

/-- A strict initialization either keeps the original point and step when the trial lowers
`φ`, or takes the trial point and reverses the step when the trial raises `φ`. -/
theorem isStart_iff
    {φ : ℝ → ℝ} {α0 h0 α h : ℝ} :
    IsStart φ α0 h0 α h ↔
      (φ (α0 + h0) < φ α0 ∧ α = α0 ∧ h = h0) ∨
        (φ α0 < φ (α0 + h0) ∧ α = α0 + h0 ∧ h = -h0) :=
  Iff.rfl

/-- The recursive pair of accepted point and signed step. Stage zero keeps the starting
pair when its trial strictly decreases `φ` and takes the trial point with the reversed step
otherwise, including ties. Each later update accepts a strictly decreasing trial and multiplies
the step by `t`. After the first failure of decrease the pair remains constant. -/
private def state (φ : ℝ → ℝ) (α0 h0 t : ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      if φ (α0 + h0) < φ α0 then
        (α0, h0)
      else
        (α0 + h0, -h0)
  | k + 1 =>
      let stage := state φ α0 h0 t k
      if φ (stage.1 + stage.2) < φ stage.1 then
        (stage.1 + stage.2, t * stage.2)
      else
        stage

/-- The accepted point `α_k` of forward–backward search with objective `φ`, starting point
`α0`, signed initial step `h0`, and step multiplier `t`. Its update laws give the
accepted point after a decrease or failure. -/
def alpha (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) : ℝ :=
  (state φ α0 h0 t k).1

/-- The signed step `h_k` of forward–backward search with objective `φ`, starting point
`α0`, signed initial step `h0`, and step multiplier `t`. Its update laws give the
signed step after a decrease or failure. -/
def h (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) : ℝ :=
  (state φ α0 h0 t k).2

/-- The stage-zero accepted point is `α0` if the initial trial strictly decreases `φ`,
and `α0 + h0` otherwise, including ties. -/
theorem alpha_zero (φ : ℝ → ℝ) (α0 h0 t : ℝ) :
    alpha φ α0 h0 t 0 = (if φ (α0 + h0) < φ α0 then α0 else α0 + h0) := by
  by_cases hlt : φ (α0 + h0) < φ α0 <;> simp [alpha, state, hlt]

/-- The stage-zero signed step is `h0` if the initial trial strictly decreases `φ`,
and `-h0` otherwise, including ties. -/
theorem h_zero (φ : ℝ → ℝ) (α0 h0 t : ℝ) :
    h φ α0 h0 t 0 = (if φ (α0 + h0) < φ α0 then h0 else -h0) := by
  by_cases hlt : φ (α0 + h0) < φ α0 <;> simp [h, state, hlt]

/-- The comparison point `α_k + h_k` tested at stage `k`. -/
@[expose] def trialPoint (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) : ℝ :=
  alpha φ α0 h0 t k + h φ α0 h0 t k

/-- When `φ (α0 + h0) ≠ φ α0`, the stage-zero point and signed step satisfy the strict
forward–backward initialization predicate. -/
theorem start_zero_of_ne
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} (hne : φ (α0 + h0) ≠ φ α0) :
    IsStart φ α0 h0 (alpha φ α0 h0 t 0) (h φ α0 h0 t 0) := by
  by_cases hlt : φ (α0 + h0) < φ α0
  · left
    simp [alpha, h, state, hlt]
  · right
    have hgt : φ α0 < φ (α0 + h0) :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    simp [alpha, h, state, hlt, hgt]

private theorem state_succ_eq_of_strictDecrease
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hdecr : φ (trialPoint φ α0 h0 t k) < φ (alpha φ α0 h0 t k)) :
    state φ α0 h0 t (k + 1) = (trialPoint φ α0 h0 t k, t * h φ α0 h0 t k) := by
  dsimp [trialPoint, alpha, h] at hdecr ⊢
  simp [state, hdecr]

private theorem state_succ_eq_of_terminalFailure
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hfail : φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k)) :
    state φ α0 h0 t (k + 1) = (alpha φ α0 h0 t k, h φ α0 h0 t k) := by
  dsimp [trialPoint, alpha, h] at hfail ⊢
  have hnot : ¬ φ ((state φ α0 h0 t k).1 + (state φ α0 h0 t k).2) < φ (state φ α0 h0 t k).1 :=
    not_lt.mpr hfail
  simp [state, hnot]

/-- A strict decrease at stage `k` forces the next accepted point to be the current trial point. -/
theorem alpha_succ_eq_trialPoint_of_strictDecrease
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hdecr : φ (trialPoint φ α0 h0 t k) < φ (alpha φ α0 h0 t k)) :
    alpha φ α0 h0 t (k + 1) = trialPoint φ α0 h0 t k := by
  simpa [alpha] using congrArg Prod.fst (state_succ_eq_of_strictDecrease hdecr)

/-- If the trial at stage `k` strictly decreases `φ`, the next signed step is `t * h_k`. -/
theorem h_succ_eq_of_strictDecrease
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hdecr : φ (trialPoint φ α0 h0 t k) < φ (alpha φ α0 h0 t k)) :
    h φ α0 h0 t (k + 1) = t * h φ α0 h0 t k := by
  simpa [h] using congrArg Prod.snd (state_succ_eq_of_strictDecrease hdecr)

/-- If the trial at stage `k` fails to decrease `φ`, the accepted point is unchanged at
stage `k + 1`. -/
theorem alpha_succ_eq_of_terminalFailure
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hfail : φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k)) :
    alpha φ α0 h0 t (k + 1) = alpha φ α0 h0 t k := by
  simpa [alpha] using congrArg Prod.fst (state_succ_eq_of_terminalFailure hfail)

/-- If the trial at stage `k` fails to decrease `φ`, the signed step is unchanged at
stage `k + 1`. -/
theorem h_succ_eq_of_terminalFailure
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hfail : φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k)) :
    h φ α0 h0 t (k + 1) = h φ α0 h0 t k := by
  simpa [h] using congrArg Prod.snd (state_succ_eq_of_terminalFailure hfail)

/-- A terminal index `k` is positive, every earlier trial strictly decreases `φ`,
and the trial at `k` fails to decrease `φ`. In particular the trial at stage zero strictly
decreases `φ`, which forces a strict initialization. -/
@[expose] def IsTerminalIndex (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) : Prop :=
  0 < k ∧
    (∀ j : ℕ, j < k → φ (trialPoint φ α0 h0 t j) < φ (alpha φ α0 h0 t j)) ∧
    φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k)

/-- A stage is terminal exactly when it is positive, each earlier trial strictly
decreases the objective, and its own trial fails to decrease the objective. -/
theorem isTerminalIndex_iff
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ} :
    IsTerminalIndex φ α0 h0 t k ↔
      0 < k ∧
        (∀ j : ℕ, j < k → φ (trialPoint φ α0 h0 t j) < φ (alpha φ α0 h0 t j)) ∧
        φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k) :=
  Iff.rfl

/-- A terminal index certifies a strict initialization of the stage-zero point and signed
step, since the trial at stage zero strictly decreases the objective. -/
theorem start {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) :
    IsStart φ α0 h0 (alpha φ α0 h0 t 0) (h φ α0 h0 t 0) := by
  have hzero : φ (trialPoint φ α0 h0 t 0) < φ (alpha φ α0 h0 t 0) :=
    hk.2.1 0 hk.1
  have hne : φ (α0 + h0) ≠ φ α0 := by
    by_cases hlt : φ (α0 + h0) < φ α0
    · exact ne_of_lt hlt
    · have hgt : φ α0 < φ (α0 + h0) := by
        simpa [trialPoint, alpha, h, state, hlt] using hzero
      exact Ne.symm (ne_of_lt hgt)
  exact start_zero_of_ne hne

/-- A terminal index is positive, so it has a preceding stage. -/
theorem pos {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) :
    0 < k :=
  hk.1

/-- Every trial before a terminal index strictly decreases `φ`. -/
theorem strictDecrease {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k j : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) (hj : j < k) :
    φ (trialPoint φ α0 h0 t j) < φ (alpha φ α0 h0 t j) :=
  hk.2.1 j hj

/-- On every stage before the terminal one, the next accepted point is the current trial point. -/
theorem alpha_succ_eq_trialPoint {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k j : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) (hj : j < k) :
    alpha φ α0 h0 t (j + 1) = trialPoint φ α0 h0 t j :=
  alpha_succ_eq_trialPoint_of_strictDecrease (strictDecrease hk hj)

/-- At each stage before a terminal index, the next signed step is the current signed
step multiplied by `t`. -/
theorem h_succ_eq {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k j : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) (hj : j < k) :
    h φ α0 h0 t (j + 1) = t * h φ α0 h0 t j :=
  h_succ_eq_of_strictDecrease (strictDecrease hk hj)

/-- At a terminal index the trial objective value is at least the value at the accepted
point. -/
theorem terminalFailure {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ}
    (hk : IsTerminalIndex φ α0 h0 t k) :
    φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k) :=
  hk.2.2

/-- The accepted point immediately preceding the positive stage `k`. -/
@[expose] def previousPoint (φ : ℝ → ℝ) (α0 h0 t : ℝ) : ∀ k : ℕ, 0 < k → ℝ
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | k + 1, _ => alpha φ α0 h0 t k

/-- The smaller of the preceding accepted point and the current trial point at a
positive stage `k`. -/
@[expose] def lowerEndpoint (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  min (previousPoint φ α0 h0 t k hk) (trialPoint φ α0 h0 t k)

/-- The larger of the preceding accepted point and the current trial point at a
positive stage `k`. -/
@[expose] def upperEndpoint (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  max (previousPoint φ α0 h0 t k hk) (trialPoint φ α0 h0 t k)

/-- The unordered closed interval between the preceding accepted point and the trial
point at a positive stage `k`. At a terminal index, the trial is the first failure of decrease. -/
@[expose] def outputInterval (φ : ℝ → ℝ) (α0 h0 t : ℝ) (k : ℕ) (hk : 0 < k) : Set ℝ :=
  Set.uIcc (previousPoint φ α0 h0 t k hk) (trialPoint φ α0 h0 t k)

/-- The output endpoints are ordered. -/
theorem lowerEndpoint_le_upperEndpoint
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ} (hk : 0 < k) :
    lowerEndpoint φ α0 h0 t k hk ≤ upperEndpoint φ α0 h0 t k hk := by
  exact min_le_max

/-- The output bracket is the ordered closed interval from `lowerEndpoint` to
`upperEndpoint`, the minimum and maximum of the two generating points. -/
theorem outputInterval_eq_Icc
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ} (hk : 0 < k) :
    outputInterval φ α0 h0 t k hk =
      Set.Icc (lowerEndpoint φ α0 h0 t k hk) (upperEndpoint φ α0 h0 t k hk) := by
  simp [outputInterval, lowerEndpoint, upperEndpoint, Set.uIcc]

/-- A point between the preceding accepted point and the current trial point belongs
to the output interval in either endpoint order. -/
theorem mem_outputInterval_of_between
    {φ : ℝ → ℝ} {α0 h0 t αStar : ℝ} {k : ℕ} (hk : 0 < k)
    (hbetween :
      previousPoint φ α0 h0 t k hk ≤ αStar ∧ αStar ≤ trialPoint φ α0 h0 t k ∨
        trialPoint φ α0 h0 t k ≤ αStar ∧ αStar ≤ previousPoint φ α0 h0 t k hk) :
    αStar ∈ outputInterval φ α0 h0 t k hk := by
  rcases hbetween with hbetween | hbetween
  · exact Set.mem_uIcc_of_le hbetween.1 hbetween.2
  · exact Set.mem_uIcc_of_ge hbetween.1 hbetween.2

/-- If both output-generating points are nonnegative, then the output interval lies in the
nonnegative ray. -/
theorem outputInterval_subset_nonneg_of_previous_nonneg_of_trialPoint_nonneg
    {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ} (hk : 0 < k)
    (hprevious : 0 ≤ previousPoint φ α0 h0 t k hk)
    (htrial : 0 ≤ trialPoint φ α0 h0 t k) :
    outputInterval φ α0 h0 t k hk ⊆ Set.Ici (0 : ℝ) := by
  -- The lower endpoint is the minimum of two nonnegative generating points.
  have hlower : 0 ≤ lowerEndpoint φ α0 h0 t k hk := by
    exact le_min hprevious htrial
  intro α hα
  -- Rewriting the unordered bracket as an ordered interval exposes the lower-bound field.
  have hα' : α ∈ Set.Icc (lowerEndpoint φ α0 h0 t k hk) (upperEndpoint φ α0 h0 t k hk) := by
    simpa [outputInterval_eq_Icc hk] using hα
  exact le_trans hlower hα'.1

/-- At a positive stage, the output bracket is a search interval if both generating
points are nonnegative and a minimizer of `φ` on the nonnegative ray lies between them. -/
theorem isSearchInterval_of_between
    {φ : ℝ → ℝ} {α0 h0 t αStar : ℝ} {k : ℕ} (hk : 0 < k)
    (hmin : IsMinOn φ (Set.Ici 0) αStar)
    (hbetween :
      previousPoint φ α0 h0 t k hk ≤ αStar ∧ αStar ≤ trialPoint φ α0 h0 t k ∨
        trialPoint φ α0 h0 t k ≤ αStar ∧ αStar ≤ previousPoint φ α0 h0 t k hk)
    (hprevious : 0 ≤ previousPoint φ α0 h0 t k hk)
    (htrial : 0 ≤ trialPoint φ α0 h0 t k) :
    LineSearch.IsSearchInterval
      φ αStar (lowerEndpoint φ α0 h0 t k hk) (upperEndpoint φ α0 h0 t k hk) := by
  rw [LineSearch.isSearchInterval_iff]
  refine ⟨hmin, ?_, ?_⟩
  -- The minimizer lies in the unordered output bracket by the between-endpoints hypothesis.
  · simpa [outputInterval_eq_Icc hk] using
      mem_outputInterval_of_between hk hbetween
  -- The entire bracket stays in `α ≥ 0` because both generating points are nonnegative.
  · simpa [outputInterval_eq_Icc hk] using
      outputInterval_subset_nonneg_of_previous_nonneg_of_trialPoint_nonneg hk hprevious htrial

end LineSearch.ForwardBackward

end
