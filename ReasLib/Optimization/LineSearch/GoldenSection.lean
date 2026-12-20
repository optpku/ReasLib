/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Golden-section search

A terminated run records the nested search intervals, two probes at each
step, and their objective values. Each continuation reuses a probe and its
value on the retained interval. At termination that interval is within the
width tolerance, and the run returns the retained probe. Separate lemmas
describe the symmetric probes on `[-1, 1]` and the two intervals allowed by
a non-strict comparison when the probe values tie.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

namespace LineSearch

/-- The right continuation of golden-section search keeps the interval
`[lam k, b k]` when its width exceeds `δ`. It reuses `mu k` and `phiMu k`
as the left observation and its value, and evaluates `φ` at the new right observation. -/
structure GoldenSectionRun.RightCaseUpdate
    (φ : ℝ → ℝ) (δ : ℝ) (a b lam mu phiLam phiMu : ℕ → ℝ) (k : ℕ) : Prop where
  continueCondition : δ < b k - lam k
  next_a : a (k + 1) = lam k
  next_b : b (k + 1) = b k
  next_lam : lam (k + 1) = mu k
  next_phiLam : phiLam (k + 1) = phiMu k
  next_mu :
    mu (k + 1) =
      a (k + 1) + Real.goldenRatio⁻¹ * (b (k + 1) - a (k + 1))
  next_phiMu : phiMu (k + 1) = φ (mu (k + 1))

/-- The left continuation of golden-section search keeps the interval
`[a k, mu k]` when its width exceeds `δ`. It reuses `lam k` and `phiLam k`
as the right observation and its value, and evaluates `φ` at the new left observation. -/
structure GoldenSectionRun.LeftCaseUpdate
    (φ : ℝ → ℝ) (δ : ℝ) (a b lam mu phiLam phiMu : ℕ → ℝ) (k : ℕ) : Prop where
  continueCondition : δ < mu k - a k
  next_a : a (k + 1) = a k
  next_b : b (k + 1) = mu k
  next_mu : mu (k + 1) = lam k
  next_phiMu : phiMu (k + 1) = phiLam k
  next_lam :
    lam (k + 1) =
      a (k + 1) + (1 - Real.goldenRatio⁻¹) * (b (k + 1) - a (k + 1))
  next_phiLam : phiLam (k + 1) = φ (lam (k + 1))

/-- The right branch stops with output `mu k` when `b k - lam k ≤ δ`. -/
structure GoldenSectionRun.RightCaseStop
    (δ output : ℝ) (b lam mu : ℕ → ℝ) (k : ℕ) : Prop where
  stop : b k - lam k ≤ δ
  output_eq : output = mu k

/-- The left branch stops with output `lam k` when `mu k - a k ≤ δ`. -/
structure GoldenSectionRun.LeftCaseStop
    (δ output : ℝ) (a lam mu : ℕ → ℝ) (k : ℕ) : Prop where
  stop : mu k - a k ≤ δ
  output_eq : output = lam k

/-- A terminated golden-section search run for a
one-dimensional objective `φ`.

The data consist of a precision `δ > 0`, interval endpoints `a k`, `b k`, interior
observations `lam k`, `mu k`, and the cached function values `phiLam k = φ (lam k)` and
`phiMu k = φ (mu k)` for `1 ≤ k ≤ terminalIndex`. At `k = 1`, the observations are placed using the exact
golden-section weights `1 - Real.goldenRatio⁻¹` and `Real.goldenRatio⁻¹`, whose decimal
approximations are `0.382` and `0.618`. For each `1 ≤ k < terminalIndex`, the method compares
`phiLam k` and `phiMu k`: if `phiLam k > phiMu k`, then the right-case update
is used and the nonterminal condition is `δ < b k - lam k`; if `phiLam k ≤ phiMu k`,
then the left-case update is used and the nonterminal condition is
`δ < mu k - a k`. At `terminalIndex`, the run stops with output `mu terminalIndex` in
the right branch and `lam terminalIndex` in the left branch. -/
structure GoldenSectionRun (φ : ℝ → ℝ) where
  δ : ℝ
  terminalIndex : ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  lam : ℕ → ℝ
  mu : ℕ → ℝ
  phiLam : ℕ → ℝ
  phiMu : ℕ → ℝ
  output : ℝ
  delta_pos : 0 < δ
  one_le_terminalIndex : 1 ≤ terminalIndex
  initialInterval : a 1 ≤ b 1
  initialLam :
    lam 1 = a 1 + (1 - Real.goldenRatio⁻¹) * (b 1 - a 1)
  initialMu :
    mu 1 = a 1 + Real.goldenRatio⁻¹ * (b 1 - a 1)
  phiLam_eval :
    ∀ k : ℕ, 1 ≤ k → k ≤ terminalIndex → phiLam k = φ (lam k)
  phiMu_eval :
    ∀ k : ℕ, 1 ≤ k → k ≤ terminalIndex → phiMu k = φ (mu k)
  rightCaseStep :
    ∀ k : ℕ, 1 ≤ k → k < terminalIndex → phiLam k > phiMu k →
      GoldenSectionRun.RightCaseUpdate φ δ a b lam mu phiLam phiMu k
  leftCaseStep :
    ∀ k : ℕ, 1 ≤ k → k < terminalIndex → phiLam k ≤ phiMu k →
      GoldenSectionRun.LeftCaseUpdate φ δ a b lam mu phiLam phiMu k
  rightCaseStop :
    phiLam terminalIndex > phiMu terminalIndex →
      GoldenSectionRun.RightCaseStop δ output b lam mu terminalIndex
  leftCaseStop :
    phiLam terminalIndex ≤ phiMu terminalIndex →
      GoldenSectionRun.LeftCaseStop δ output a lam mu terminalIndex

/-- Construct a right continuation from the width bound, the new endpoints and probes,
and their objective evaluations. Reusing the current right probe transfers its cached
value to the next left probe. -/
def GoldenSectionRun.RightCaseUpdate.ofEvaluations
    {φ : ℝ → ℝ} {δ : ℝ} {a b lam mu phiLam phiMu : ℕ → ℝ} {k : ℕ}
    (hWidth : δ < b k - lam k)
    (hNextA : a (k + 1) = lam k) (hNextB : b (k + 1) = b k)
    (hNextLam : lam (k + 1) = mu k)
    (hNextMu : mu (k + 1) =
      a (k + 1) + Real.goldenRatio⁻¹ * (b (k + 1) - a (k + 1)))
    (hPhiMu : phiMu k = φ (mu k))
    (hNextPhiLam : phiLam (k + 1) = φ (lam (k + 1)))
    (hNextPhiMu : phiMu (k + 1) = φ (mu (k + 1))) :
    GoldenSectionRun.RightCaseUpdate φ δ a b lam mu phiLam phiMu k :=
  GoldenSectionRun.RightCaseUpdate.mk hWidth hNextA hNextB hNextLam
    (by rw [hNextPhiLam, hNextLam, ← hPhiMu]) hNextMu hNextPhiMu

/-- Construct a left continuation from the width bound, the new endpoints and probes,
and their objective evaluations. Reusing the current left probe transfers its cached
value to the next right probe. -/
def GoldenSectionRun.LeftCaseUpdate.ofEvaluations
    {φ : ℝ → ℝ} {δ : ℝ} {a b lam mu phiLam phiMu : ℕ → ℝ} {k : ℕ}
    (hWidth : δ < mu k - a k)
    (hNextA : a (k + 1) = a k) (hNextB : b (k + 1) = mu k)
    (hNextMu : mu (k + 1) = lam k)
    (hNextLam : lam (k + 1) =
      a (k + 1) + (1 - Real.goldenRatio⁻¹) * (b (k + 1) - a (k + 1)))
    (hPhiLam : phiLam k = φ (lam k))
    (hNextPhiLam : phiLam (k + 1) = φ (lam (k + 1)))
    (hNextPhiMu : phiMu (k + 1) = φ (mu (k + 1))) :
    GoldenSectionRun.LeftCaseUpdate φ δ a b lam mu phiLam phiMu k :=
  GoldenSectionRun.LeftCaseUpdate.mk hWidth hNextA hNextB hNextMu
    (by rw [hNextPhiMu, hNextMu, ← hPhiLam]) hNextLam hNextPhiLam

/-- The right branch can return `mu k` when the retained interval has width at most `δ`. -/
def GoldenSectionRun.RightCaseStop.atProbe {δ : ℝ} {b lam : ℕ → ℝ} (mu : ℕ → ℝ) {k : ℕ}
    (h : b k - lam k ≤ δ) : GoldenSectionRun.RightCaseStop δ (mu k) b lam mu k :=
  GoldenSectionRun.RightCaseStop.mk h rfl

/-- The left branch can return `lam k` when the retained interval has width at most `δ`. -/
def GoldenSectionRun.LeftCaseStop.atProbe {δ : ℝ} {a mu : ℕ → ℝ} (lam : ℕ → ℝ) {k : ℕ}
    (h : mu k - a k ≤ δ) : GoldenSectionRun.LeftCaseStop δ (lam k) a lam mu k :=
  GoldenSectionRun.LeftCaseStop.mk h rfl

namespace GoldenSectionRun

/-- The recorded step indices of a golden-section run are the natural numbers
from `1` through `terminalIndex`, inclusive. -/
@[expose]
def stepIndices {φ : ℝ → ℝ} (A : GoldenSectionRun φ) : Set ℕ :=
  Set.Icc (1 : ℕ) A.terminalIndex

/-- The membership operation for a golden-section run tests whether a natural
number is one of its recorded step indices. -/
@[expose, implicit_reducible]
def stepMembership {φ : ℝ → ℝ} : Membership ℕ (GoldenSectionRun φ) where
  mem A k := k ∈ A.stepIndices

/-- A natural number is a recorded step index exactly when it lies between
`1` and `terminalIndex`, inclusive. -/
theorem mem_stepIndices_iff {φ : ℝ → ℝ} (A : GoldenSectionRun φ) (k : ℕ) :
    k ∈ A.stepIndices ↔ 1 ≤ k ∧ k ≤ A.terminalIndex :=
  Iff.rfl

/-- The search interval `[a_k, b_k]` carried by a golden-section run at index `k`. -/
@[expose]
def searchInterval {φ : ℝ → ℝ} (A : GoldenSectionRun φ) (k : ℕ) : Set ℝ :=
  Set.Icc (A.a k) (A.b k)

end GoldenSectionRun

noncomputable section

/-- The left `0.618`-method trial point on `[-1, 1]`. -/
@[expose]
def goldenLeftProbe : ℝ :=
  2 - Real.sqrt 5

/-- The right `0.618`-method trial point on `[-1, 1]`. -/
@[expose]
def goldenRightProbe : ℝ :=
  Real.sqrt 5 - 2

/-- The left admissible retained interval after the first `0.618` step on `[-1, 1]`. -/
@[expose]
def goldenLeftInterval : Set ℝ :=
  Set.Icc (-1 : ℝ) goldenRightProbe

/-- The right admissible retained interval after the first `0.618` step on `[-1, 1]`. -/
@[expose]
def goldenRightInterval : Set ℝ :=
  Set.Icc goldenLeftProbe (1 : ℝ)

/-- The `0.618`-method trial points are negatives of one another. -/
theorem goldenLeftProbe_eq_neg_rightProbe :
    goldenLeftProbe = -goldenRightProbe := by
  dsimp [goldenLeftProbe, goldenRightProbe]
  rw [neg_sub]

/-- The right `0.618`-method trial point lies in the nonnegative ray. -/
theorem goldenRightProbe_nonneg :
    0 ≤ goldenRightProbe := by
  dsimp [goldenRightProbe]
  refine sub_nonneg.mpr ?_
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- The right `0.618`-method trial point lies to the left of `1`. -/
theorem goldenRightProbe_le_one :
    goldenRightProbe ≤ 1 := by
  dsimp [goldenRightProbe]
  have hs : Real.sqrt 5 ≤ (3 : ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hs' : Real.sqrt 5 - 2 ≤ (1 : ℝ) := by
    linarith
  exact hs'

/-- The left `0.618`-method trial point lies to the right of `-1`. -/
theorem neg_one_le_goldenLeftProbe :
    (-1 : ℝ) ≤ goldenLeftProbe := by
  rw [goldenLeftProbe_eq_neg_rightProbe]
  simpa using neg_le_neg goldenRightProbe_le_one

/-- The left `0.618`-method trial point lies in the nonpositive ray. -/
theorem goldenLeftProbe_nonpos :
    goldenLeftProbe ≤ 0 := by
  rw [goldenLeftProbe_eq_neg_rightProbe]
  exact neg_nonpos.mpr goldenRightProbe_nonneg

/-- `0` belongs to the left retained `0.618` interval. -/
theorem zero_mem_goldenLeftInterval :
    (0 : ℝ) ∈ goldenLeftInterval := by
  exact ⟨by norm_num, goldenRightProbe_nonneg⟩

/-- `0` belongs to the right retained `0.618` interval. -/
theorem zero_mem_goldenRightInterval :
    (0 : ℝ) ∈ goldenRightInterval := by
  exact ⟨goldenLeftProbe_nonpos, by norm_num⟩

/-- The left retained `0.618` interval remains inside the initial interval `[-1, 1]`. -/
theorem goldenLeftInterval_subset :
    goldenLeftInterval ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  exact ⟨hx.1, le_trans hx.2 goldenRightProbe_le_one⟩

/-- The right retained `0.618` interval remains inside the initial interval `[-1, 1]`. -/
theorem goldenRightInterval_subset :
    goldenRightInterval ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  exact ⟨le_trans neg_one_le_goldenLeftProbe hx.1, hx.2⟩

/-- Equal objective values at probes `l` and `r` allow either candidate closed interval
to be retained under the two non-strict golden-section comparisons. -/
theorem goldenRetainedInterval_iff_of_eq (f : ℝ → ℝ) (a b l r : ℝ) (I : Set ℝ)
    (h : f l = f r) :
    ((f l ≤ f r ∧ I = Set.Icc a r) ∨ (f r ≤ f l ∧ I = Set.Icc l b)) ↔
      I = Set.Icc a r ∨ I = Set.Icc l b := by
  simp [h]

end

end LineSearch
