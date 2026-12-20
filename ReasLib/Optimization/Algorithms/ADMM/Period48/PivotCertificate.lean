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
public import ReasLib.Optimization.Algorithms.ADMM.Period48.TrailingMidpointCertificate
public import ReasLib.Optimization.Algorithms.ADMM.Period48.MidpointElimination

/-!
# Exact pivot certificate for the period-48 matrix

The first 48 pivots are computed from `2K - I₉₆`, and the certified midpoint
allows the remaining 48 to be checked in a separate run. The two lists match
the exact integer pivot table. Every pivot is at least one, so the leading
principal determinants are strictly positive.
-/

@[expose] public section

namespace ConsensusADMM.Period48.FractionFree

-- Rewrite to the proved scalar-keyed recurrence before proof-producing evaluation.
-- Its explicit stage and coordinate arguments keep memoization keys small.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option cbv.maxSteps 100000000 in
/-- The first forty-eight pivots of fraction-free elimination starting at index zero
on `j0 = 2K - I₉₆` agree in order with the first forty-eight entries of `pivotTable`. -/
lemma pivotsFirstHalf_eq : (runFromAt 0 j0 48).2 = (List.ofFn pivotTable).take 48 := by
  -- A closed equation between computable integer lists: proof-producing
  -- call-by-value evaluation shares repeated entries of the elimination.
  rw [← keyedPivots_eq_runFromAt]
  decide_cbv

/-- The diagonal pivots of the elimination are the recorded ones. -/
lemma pivotsComputed_eq : pivotsComputed = List.ofFn pivotTable := by
  -- The run of ninety-six steps splits after forty-eight steps, and each half is identified
  -- with the corresponding half of the recorded pivots by the kernel checks above.
  have hsplit : (runFromAt 0 j0 96).2 =
      (runFromAt 0 j0 48).2 ++ (runFromAt 48 (runFromAt 0 j0 48).1 48).2 :=
    runFromAt_snd_add 0 48 48 j0
  rw [pivotsComputed, pivotsRun, hsplit, pivotsFirstHalf_eq, stageMid_eq,
    pivotsSecondHalf_eq, List.take_append_drop]

/-- The `k`-th pivot of the fraction-free elimination is the `k`-th recorded pivot. -/
lemma pivot_eq_table (k : Fin 96) : pivot k = pivotTable k := by
  -- Compare the recorded literals with the collected pivots through the closed kernel
  -- check and read off the entry at the index `k`.
  have h := pivotsComputed_getElem? k
  rw [pivotsComputed_eq] at h
  simp only [List.getElem?_ofFn, dite_eq_left k.isLt] at h
  have h' : pivotTable ⟨k.val, k.isLt⟩ = pivot k := Option.some.inj h
  exact h'.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option cbv.maxSteps 100000000 in
/-- Every leading principal determinant of the integer matrix `2K - I₉₆` is strictly
positive. The identity `pivot_eq_det` transfers positivity from the fraction-free pivots,
whose values agree with the recorded pivot table. -/
lemma principal_det_pos (k : Fin 96) : 0 < (principal k).det := by
  -- The pivot is the determinant of the leading principal submatrix, and the recorded
  -- literals show that every pivot is positive.
  rw [← pivot_eq_det, pivot_eq_table k]
  fin_cases k <;> decide_cbv

/-- Every pivot of the fraction-free elimination of `2K - I₉₆` is at least `1`. -/
theorem one_le_pivot (k : Fin 96) : 1 ≤ pivot k := by
  -- The pivot is the determinant of the leading principal submatrix, which the
  -- certificate shows to be a strictly positive integer.
  rw [pivot_eq_det]
  have h := principal_det_pos k
  omega

end ConsensusADMM.Period48.FractionFree
