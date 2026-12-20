/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Tactic.Ring

/-!
# The gambler's ruin transition kernel

The gambler's ruin walk on `{0, …, N}` has absorbing endpoints. From an
interior state it moves up with probability `r` and down with probability
`1 - r`. For `0 ≤ r ≤ 1`, the extended nonnegative transition matrix is
stochastic, the associated kernel is Markov, and taking the real value of
each entry recovers the real transition matrix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

namespace ProbabilityTheory

/-- The extended nonnegative real transition matrix for gambler's ruin on `{0, ..., N}`
with gain probability `r` and absorbing endpoints. -/
@[expose] def gamblerRuinTransitionMatrix (N : ℕ) (r : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ≥0∞ :=
  fun i j ↦
    if i = 0 then
      if j = 0 then 1 else 0
    else if i = Fin.last N then
      if j = Fin.last N then 1 else 0
    else if j.1 = i.1 + 1 then
      ENNReal.ofReal r
    else if i.1 = j.1 + 1 then
      ENNReal.ofReal (1 - r)
    else
      0

/-- The one-step kernel associated with the gambler's ruin transition matrix. -/
abbrev gamblerRuinKernel (N : ℕ) (r : ℝ) :
    Kernel (Fin (N + 1)) (Fin (N + 1)) :=
  discreteMatrixKernel (gamblerRuinTransitionMatrix N r)

/-- The real gambler's ruin transition matrix on `{0, ..., N}`, with absorbing endpoints
and interior step weights `r` and `1 - r`, for characteristic-polynomial and spectral
computations. -/
@[expose] def gamblerRuinTransitionMatrixReal (N : ℕ) (r : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦
    if i = 0 then
      if j = 0 then 1 else 0
    else if i = Fin.last N then
      if j = Fin.last N then 1 else 0
    else if j.1 = i.1 + 1 then
      r
    else if i.1 = j.1 + 1 then
      1 - r
    else
      0

-- Proof sketch: for `0 ≤ r ≤ 1`, the off-diagonal masses `r` and `1 - r` are nonnegative, so
-- taking `toReal` entrywise on the canonical `ℝ≥0∞` transition matrix recovers the usual real
-- transition matrix used in the linear-algebra calculations.
/-- In the probabilistic regime `0 ≤ r ≤ 1`, the real bridge is obtained by taking `toReal`
entrywise on the canonical gambler's ruin transition matrix. -/
theorem gamblerRuinTransitionMatrixReal_eq_toReal
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    gamblerRuinTransitionMatrixReal N r = fun i j ↦ (gamblerRuinTransitionMatrix N r i j).toReal :=
  by
    -- Proof comment: compare the two matrices entrywise and follow the same boundary/interior
    -- case split used in their definitions.
    ext i j
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix]
      · simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hj0]
    · by_cases hiN : i = Fin.last N
      · subst hiN
        have hNpos : N ≠ 0 := by
          intro hN0
          apply hi0
          subst hN0
          rfl
        by_cases hjN : j = Fin.last N
        · subst hjN
          simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hNpos]
        · simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hi0, hjN]
      · by_cases hright : j.1 = i.1 + 1
        · -- Proof comment: on the right-neighbor entry, `toReal (ofReal r) = r`.
          simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hi0, hiN, hright,
            ENNReal.toReal_ofReal, hr0]
        · by_cases hleft : i.1 = j.1 + 1
          · -- Proof comment: on the left-neighbor entry, `toReal (ofReal (1 - r)) = 1 - r`.
            have hright' : ¬j.1 = j.1 + 1 + 1 := by
              omega
            simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hi0, hiN, hleft,
              hright', ENNReal.toReal_ofReal, sub_nonneg.mpr hr1]
          · simp [gamblerRuinTransitionMatrixReal, gamblerRuinTransitionMatrix, hi0, hiN, hright,
              hleft]

/-- For `0 ≤ r ≤ 1`, each row of the gambler's ruin transition matrix has total mass one.
The boundary rows are point masses, and the interior rows are supported on the two neighbors,
with weights `r` and `1 - r` that may vanish at the probability endpoints. -/
theorem gamblerRuinTransitionMatrix_isStochastic
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsStochasticMatrix (gamblerRuinTransitionMatrix N r) := by
  intro i
  classical
  by_cases hi0 : i = 0
  · subst hi0
    -- Proof comment: the row at the absorbing state `0` is a Dirac mass at `0`.
    have hsupport :
        ∀ j ∉ ({0} : Finset (Fin (N + 1))), gamblerRuinTransitionMatrix N r 0 j = 0 := by
      intro j hj
      have hj0 : j ≠ 0 := by
        intro h
        exact hj (by simp [h])
      simp [gamblerRuinTransitionMatrix, hj0]
    rw [tsum_eq_sum hsupport]
    simp [gamblerRuinTransitionMatrix]
  · by_cases hiN : i = Fin.last N
    · subst hiN
      have hNpos : N ≠ 0 := by
        intro hN0
        apply hi0
        subst hN0
        rfl
      -- Proof comment: the row at the absorbing state `N` is a Dirac mass at `N`.
      have hsupport :
          ∀ j ∉ ({Fin.last N} : Finset (Fin (N + 1))),
            gamblerRuinTransitionMatrix N r (Fin.last N) j = 0 := by
        intro j hj
        have hjN : j ≠ Fin.last N := by
          intro h
          exact hj (by simp [h])
        simp [gamblerRuinTransitionMatrix, hjN, hNpos]
      rw [tsum_eq_sum hsupport]
      simp [gamblerRuinTransitionMatrix, hNpos]
    · have hi0_nat : i.1 ≠ 0 := by
        intro h
        apply hi0
        exact Fin.ext h
      have hi_lt_N : i.1 < N := by
        by_contra h
        have hi_ge_N : N ≤ i.1 := Nat.not_lt.mp h
        have hi_eq_last : i.1 = N := by omega
        apply hiN
        exact Fin.ext hi_eq_last
      have hpred_lt : i.1 - 1 < N + 1 := by
        omega
      have hsucc_lt : i.1 + 1 < N + 1 := by
        omega
      let jPrev : Fin (N + 1) := ⟨i.1 - 1, hpred_lt⟩
      let jNext : Fin (N + 1) := ⟨i.1 + 1, hsucc_lt⟩
      have hjPrev_step : i.1 = jPrev.1 + 1 := by
        dsimp [jPrev]
        omega
      have hjNext_step : jNext.1 = i.1 + 1 := by
        dsimp [jNext]
      have hpair : jPrev ≠ jNext := by
        intro h
        have hvals : jPrev.1 = jNext.1 := congrArg Fin.val h
        dsimp [jPrev, jNext] at hvals
        omega
      have hsupport :
          ∀ j ∉ ({jPrev, jNext} : Finset (Fin (N + 1))),
            gamblerRuinTransitionMatrix N r i j = 0 := by
        intro j hj
        have hjPrev : j ≠ jPrev := by
          intro h
          exact hj (by simp [h])
        have hjNext : j ≠ jNext := by
          intro h
          exact hj (by simp [h])
        have hright : j.1 ≠ i.1 + 1 := by
          intro h
          apply hjNext
          exact Fin.ext <| by
            dsimp [jNext]
            exact h
        have hleft : i.1 ≠ j.1 + 1 := by
          intro h
          apply hjPrev
          exact Fin.ext <| by
            dsimp [jPrev]
            omega
        simp [gamblerRuinTransitionMatrix, hi0, hiN, hright, hleft]
      rw [tsum_eq_sum hsupport]
      -- Proof comment: an interior row is supported on the two neighbors `i - 1` and `i + 1`.
      have hprev_far : ¬jPrev.1 = jPrev.1 + 1 + 1 := by
        dsimp [jPrev]
        omega
      have hprev :
          gamblerRuinTransitionMatrix N r i jPrev = ENNReal.ofReal (1 - r) := by
        simp [gamblerRuinTransitionMatrix, hi0, hiN, hjPrev_step, hprev_far]
      have hnext :
          gamblerRuinTransitionMatrix N r i jNext = ENNReal.ofReal r := by
        simp [gamblerRuinTransitionMatrix, hi0, hiN, hjNext_step]
      have hadd :
          ENNReal.ofReal r + ENNReal.ofReal (1 - r) = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1)]
        congr 1
        ring
      rw [Finset.sum_pair hpair, hprev, hnext]
      simpa [add_comm] using hadd

/-- The gambler's ruin kernel is a Markov kernel whenever `0 ≤ r ≤ 1`. -/
theorem gamblerRuinKernel_isMarkovKernel
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (gamblerRuinKernel N r) :=
  discreteMatrixKernel_isMarkovKernel _ (gamblerRuinTransitionMatrix_isStochastic N hr0 hr1)

end ProbabilityTheory
