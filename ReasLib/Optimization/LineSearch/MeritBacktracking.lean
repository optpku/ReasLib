/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Goldstein
public import Mathlib.Order.Interval.Set.Basic

/-!
# Backtracking on merit profiles

A merit backtracking search starts at step length one and tests each trial
against a sufficient-decrease bound using that trial's merit profile and
initial slope. The accepted prefix records an admissible penalty at every
attempt and requires each rejected step to be followed by a trial in a
scaled interval. The last trial is the first to satisfy sufficient decrease.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

@[expose] public section

namespace LineSearch

/-- For a real merit profile `Φ`, stored slope `phiDerivAtZero`, coefficient `μ`, and trial
steplength `β`, sufficient decrease is the upper bound
`Φ(β) ≤ Φ(0) + μ * β * phiDerivAtZero`. -/
theorem meritSufficientDecrease_iff
    (Φ : ℝ → ℝ) (phiDerivAtZero μ β : ℝ) :
    goldsteinSufficientDecrease Φ phiDerivAtZero μ β ↔
      Φ β ≤ Φ 0 + μ * β * phiDerivAtZero :=
  Iff.rfl

/-- The new trial steplength `βNext` lies in the closed interval
`[β₁ * βPrev, β₂ * βPrev]` determined by the previous steplength `βPrev`. -/
def backtrackingInterval
    (β₁ β₂ βPrev βNext : ℝ) : Prop :=
  βNext ∈ Set.Icc (β₁ * βPrev) (β₂ * βPrev)

/-- A backtracking successor lies in the closed interval obtained by multiplying each
endpoint factor by the previous steplength. -/
theorem backtrackingInterval_iff
    (β₁ β₂ βPrev βNext : ℝ) :
    backtrackingInterval β₁ β₂ βPrev βNext ↔
      βNext ∈ Set.Icc (β₁ * βPrev) (β₂ * βPrev) :=
  Iff.rfl

/-- An accepted merit backtracking prefix starts with steplength one and has admissible
penalties at every attempted index. Each earlier trial fails the sufficient-decrease test for
its own merit profile and stored slope, and its successor steplength lies in the scaled
backtracking interval. The trial at `acceptedIndex` passes its sufficient-decrease test. -/
def IsAcceptedMeritBacktracking
    (β₁ β₂ μ : ℝ)
    (Φ : ℕ → ℝ → ℝ)
    (phiDerivAtZero : ℕ → ℝ)
    (sigmaCondition : ℕ → ℝ → Prop)
    (beta sigma : ℕ → ℝ)
    (acceptedIndex : ℕ) : Prop :=
  beta 0 = 1 ∧
    sigmaCondition acceptedIndex (sigma acceptedIndex) ∧
    goldsteinSufficientDecrease
      (Φ acceptedIndex)
      (phiDerivAtZero acceptedIndex)
      μ
      (beta acceptedIndex) ∧
    (∀ j : ℕ, j < acceptedIndex →
      sigmaCondition j (sigma j) ∧
        ¬ goldsteinSufficientDecrease
          (Φ j)
          (phiDerivAtZero j)
          μ
          (beta j)) ∧
    ∀ j : ℕ, j < acceptedIndex →
      backtrackingInterval β₁ β₂ (beta j) (beta (j + 1))

/-- An accepted merit prefix is characterized by the initial unit steplength,
admissibility and sufficient decrease at the accepted index, and admissibility, failed
decrease, and the scaled successor interval at every earlier index. -/
theorem isAcceptedMeritBacktracking_iff
    (β₁ β₂ μ : ℝ)
    (Φ : ℕ → ℝ → ℝ)
    (phiDerivAtZero : ℕ → ℝ)
    (sigmaCondition : ℕ → ℝ → Prop)
    (beta sigma : ℕ → ℝ)
    (acceptedIndex : ℕ) :
    IsAcceptedMeritBacktracking
        β₁ β₂ μ Φ phiDerivAtZero sigmaCondition beta sigma acceptedIndex ↔
      beta 0 = 1 ∧
        sigmaCondition acceptedIndex (sigma acceptedIndex) ∧
        goldsteinSufficientDecrease
          (Φ acceptedIndex)
          (phiDerivAtZero acceptedIndex)
          μ
          (beta acceptedIndex) ∧
        (∀ j : ℕ, j < acceptedIndex →
          sigmaCondition j (sigma j) ∧
            ¬ goldsteinSufficientDecrease
              (Φ j)
              (phiDerivAtZero j)
              μ
              (beta j)) ∧
        ∀ j : ℕ, j < acceptedIndex →
          backtrackingInterval β₁ β₂ (beta j) (beta (j + 1)) :=
  Iff.rfl

end LineSearch
