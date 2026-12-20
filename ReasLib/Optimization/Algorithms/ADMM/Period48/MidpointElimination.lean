/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.FractionFree
public import ReasLib.Optimization.Algorithms.ADMM.Period48.PivotData

/-!
# Fraction-free elimination from the recorded midpoint

A scalar recurrence starts with the recorded midpoint matrix and continues
fraction-free elimination from pivot index 48. It agrees entry by entry with
the corresponding matrix recurrence. Its last 48 pivots are checked against
the second half of the recorded pivot table.
-/

@[expose] public section

namespace ConsensusADMM.Period48.FractionFree

/-- The integer entry after `k` fraction-free elimination steps from the recorded midpoint
matrix, starting at offset 48. Its memoization keys are the step and the two natural
coordinates, so recursive calls do not carry the large literal midpoint matrix. -/
def midpointEntry : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => stageMid (Fin.ofNat 96 i) (Fin.ofNat 96 j)
  | k + 1, i, j =>
    let pivot := (k + 48) % 96
    let previous := (k + 48 - 1) % 96
    if pivot < i ∧ pivot < j then
      (midpointEntry k pivot pivot * midpointEntry k i j -
        midpointEntry k i pivot * midpointEntry k pivot j) /
          (if k + 48 = 0 then 1 else midpointEntry k previous previous)
    else midpointEntry k i j

/-- At every step and pair of natural coordinates, the midpoint recurrence agrees with
the generic keyed recurrence started at offset 48 from the recorded midpoint matrix. -/
theorem midpointEntry_eq_keyedEntry (n i j : ℕ) :
    midpointEntry n i j = keyedEntry 48 stageMid n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [midpointEntry, keyedEntry, ih]

/-- The first `n` pivots of the midpoint recurrence, read in order at step `k` from
the diagonal coordinate `(k + 48) % 96`. -/
def midpointPivots (n : ℕ) : List ℤ :=
  (List.range n).map fun k ↦ midpointEntry k ((k + 48) % 96) ((k + 48) % 96)

/-- For every length `n`, the midpoint recurrence gives the same ordered pivot list
as the matrix-valued elimination run from the recorded midpoint matrix at offset 48. -/
theorem midpointPivots_eq_runFromAt (n : ℕ) :
    midpointPivots n = (runFromAt 48 stageMid n).2 := by
  rw [← keyedPivots_eq_runFromAt]
  simp only [midpointPivots, keyedPivots, midpointEntry_eq_keyedEntry]

-- Rewrite to the proved scalar-keyed recurrence before proof-producing evaluation.
-- Its explicit stage and coordinate arguments keep memoization keys small.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option cbv.maxSteps 100000000 in
/-- The pivots recorded by the last forty-eight elimination steps, started from the recorded
intermediate stage, are the last forty-eight recorded pivots. -/
lemma pivotsSecondHalf_eq :
    (runFromAt 48 stageMid 48).2 = (List.ofFn pivotTable).drop 48 := by
  -- A closed equation between computable integer lists: proof-producing evaluation of the second half
  -- of the elimination started from the recorded intermediate stage.  The stage is a literal
  -- rather than a definition that has to be unfolded step by step, which keeps the recursion
  -- depth of the evaluation inside the kernel budget.
  rw [← midpointPivots_eq_runFromAt]
  decide_cbv

end ConsensusADMM.Period48.FractionFree
