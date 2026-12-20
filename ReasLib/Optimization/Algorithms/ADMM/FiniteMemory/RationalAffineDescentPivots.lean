/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineDescentEntries

/-!
# Exact pivots for the affine ADMM descent certificate

For the principal descent matrix at the extended relaxation endpoint, the
explicit rational factors satisfy the diagonal and lower-column recurrences
of an `LDLᵀ` factorization. Each recurrence is checked in the chosen order
of the eighteen scalar coordinates.

The checked recurrences and pivot bounds give `PositivePivots` with threshold
`1 / 10000000`, supplying the principal-matrix positivity used by the
affine certificate.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

namespace ADMM.FiniteMemory.Reconstruction.EndpointLower.Descent

/-- Diagonal recurrence for every coordinate of the affine descent certificate. -/
theorem pivotRecurrence (i : Fin 9 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  revert i
  decide +kernel

/-- For a row of strictly greater rank than the column, the lower entry is the matrix entry
minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 9 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  revert i j h
  decide +kernel

/-- Local pivot recurrence at scalar coordinate 0. -/
theorem pivot0 : type_of% (pivotRecurrence (0, 0)) := pivotRecurrence (0, 0)

/-- Local lower-column recurrence at scalar coordinate 0. -/
theorem lower0 : type_of% (lowerRecurrence (0, 0)) := lowerRecurrence (0, 0)

/-- Local pivot recurrence at scalar coordinate 1. -/
theorem pivot1 : type_of% (pivotRecurrence (0, 1)) := pivotRecurrence (0, 1)

/-- Local lower-column recurrence at scalar coordinate 1. -/
theorem lower1 : type_of% (lowerRecurrence (0, 1)) := lowerRecurrence (0, 1)

/-- Local pivot recurrence at scalar coordinate 2. -/
theorem pivot2 : type_of% (pivotRecurrence (1, 0)) := pivotRecurrence (1, 0)

/-- Local lower-column recurrence at scalar coordinate 2. -/
theorem lower2 : type_of% (lowerRecurrence (1, 0)) := lowerRecurrence (1, 0)

/-- Local pivot recurrence at scalar coordinate 3. -/
theorem pivot3 : type_of% (pivotRecurrence (1, 1)) := pivotRecurrence (1, 1)

/-- Local lower-column recurrence at scalar coordinate 3. -/
theorem lower3 : type_of% (lowerRecurrence (1, 1)) := lowerRecurrence (1, 1)

/-- Local pivot recurrence at scalar coordinate 4. -/
theorem pivot4 : type_of% (pivotRecurrence (2, 0)) := pivotRecurrence (2, 0)

/-- Local lower-column recurrence at scalar coordinate 4. -/
theorem lower4 : type_of% (lowerRecurrence (2, 0)) := lowerRecurrence (2, 0)

/-- Local pivot recurrence at scalar coordinate 5. -/
theorem pivot5 : type_of% (pivotRecurrence (2, 1)) := pivotRecurrence (2, 1)

/-- Local lower-column recurrence at scalar coordinate 5. -/
theorem lower5 : type_of% (lowerRecurrence (2, 1)) := lowerRecurrence (2, 1)

/-- Local pivot recurrence at scalar coordinate 6. -/
theorem pivot6 : type_of% (pivotRecurrence (3, 0)) := pivotRecurrence (3, 0)

/-- Local lower-column recurrence at scalar coordinate 6. -/
theorem lower6 : type_of% (lowerRecurrence (3, 0)) := lowerRecurrence (3, 0)

/-- Local pivot recurrence at scalar coordinate 7. -/
theorem pivot7 : type_of% (pivotRecurrence (3, 1)) := pivotRecurrence (3, 1)

/-- Local lower-column recurrence at scalar coordinate 7. -/
theorem lower7 : type_of% (lowerRecurrence (3, 1)) := lowerRecurrence (3, 1)

/-- Local pivot recurrence at scalar coordinate 8. -/
theorem pivot8 : type_of% (pivotRecurrence (4, 0)) := pivotRecurrence (4, 0)

/-- Local lower-column recurrence at scalar coordinate 8. -/
theorem lower8 : type_of% (lowerRecurrence (4, 0)) := lowerRecurrence (4, 0)

/-- Local pivot recurrence at scalar coordinate 9. -/
theorem pivot9 : type_of% (pivotRecurrence (4, 1)) := pivotRecurrence (4, 1)

/-- Local lower-column recurrence at scalar coordinate 9. -/
theorem lower9 : type_of% (lowerRecurrence (4, 1)) := lowerRecurrence (4, 1)

/-- Local pivot recurrence at scalar coordinate 10. -/
theorem pivot10 : type_of% (pivotRecurrence (5, 0)) := pivotRecurrence (5, 0)

/-- Local lower-column recurrence at scalar coordinate 10. -/
theorem lower10 : type_of% (lowerRecurrence (5, 0)) := lowerRecurrence (5, 0)

/-- Local pivot recurrence at scalar coordinate 11. -/
theorem pivot11 : type_of% (pivotRecurrence (5, 1)) := pivotRecurrence (5, 1)

/-- Local lower-column recurrence at scalar coordinate 11. -/
theorem lower11 : type_of% (lowerRecurrence (5, 1)) := lowerRecurrence (5, 1)

/-- Local pivot recurrence at scalar coordinate 12. -/
theorem pivot12 : type_of% (pivotRecurrence (6, 0)) := pivotRecurrence (6, 0)

/-- Local lower-column recurrence at scalar coordinate 12. -/
theorem lower12 : type_of% (lowerRecurrence (6, 0)) := lowerRecurrence (6, 0)

/-- Local pivot recurrence at scalar coordinate 13. -/
theorem pivot13 : type_of% (pivotRecurrence (6, 1)) := pivotRecurrence (6, 1)

/-- Local lower-column recurrence at scalar coordinate 13. -/
theorem lower13 : type_of% (lowerRecurrence (6, 1)) := lowerRecurrence (6, 1)

/-- Local pivot recurrence at scalar coordinate 14. -/
theorem pivot14 : type_of% (pivotRecurrence (7, 0)) := pivotRecurrence (7, 0)

/-- Local lower-column recurrence at scalar coordinate 14. -/
theorem lower14 : type_of% (lowerRecurrence (7, 0)) := lowerRecurrence (7, 0)

/-- Local pivot recurrence at scalar coordinate 15. -/
theorem pivot15 : type_of% (pivotRecurrence (7, 1)) := pivotRecurrence (7, 1)

/-- Local lower-column recurrence at scalar coordinate 15. -/
theorem lower15 : type_of% (lowerRecurrence (7, 1)) := lowerRecurrence (7, 1)

/-- Local pivot recurrence at scalar coordinate 16. -/
theorem pivot16 : type_of% (pivotRecurrence (8, 0)) := pivotRecurrence (8, 0)

/-- Local lower-column recurrence at scalar coordinate 16. -/
theorem lower16 : type_of% (lowerRecurrence (8, 0)) := lowerRecurrence (8, 0)

/-- Local pivot recurrence at scalar coordinate 17. -/
theorem pivot17 : type_of% (pivotRecurrence (8, 1)) := pivotRecurrence (8, 1)

/-- Local lower-column recurrence at scalar coordinate 17. -/
theorem lower17 : type_of% (lowerRecurrence (8, 1)) := lowerRecurrence (8, 1)

/-- Every computed rational LDL pivot of the affine-extension descent matrix strictly
exceeds `1 / 10000000`. -/
theorem candidatePositive : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD _
    pivotRecurrence lowerRecurrence ?_
  decide +kernel

end ADMM.FiniteMemory.Reconstruction.EndpointLower.Descent
