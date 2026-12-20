/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateLookups

/-!
# Positive pivots for the pilot ADMM certificate

The diagonal and lower-column recurrences verify the rational LDL factors on
the eighteen paired coordinates. The resulting positive-pivot certificate
uses the uniform pivot bound `1 / 10000000`.
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

namespace ADMM.FiniteMemory.Reconstruction.Pilot

/-- Diagonal recurrence for every coordinate of the pilot certificate. -/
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

/-- The diagonal pivot recurrence at scalar coordinate 0 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence0 : type_of% (pivotRecurrence (0, 0)) := pivotRecurrence (0, 0)

/-- The lower-column recurrence at scalar coordinate 0 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence0 : type_of% (lowerRecurrence (0, 0)) := lowerRecurrence (0, 0)

/-- The diagonal pivot recurrence at scalar coordinate 1 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence1 : type_of% (pivotRecurrence (0, 1)) := pivotRecurrence (0, 1)

/-- The lower-column recurrence at scalar coordinate 1 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence1 : type_of% (lowerRecurrence (0, 1)) := lowerRecurrence (0, 1)

/-- The diagonal pivot recurrence at scalar coordinate 2 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence2 : type_of% (pivotRecurrence (1, 0)) := pivotRecurrence (1, 0)

/-- The lower-column recurrence at scalar coordinate 2 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence2 : type_of% (lowerRecurrence (1, 0)) := lowerRecurrence (1, 0)

/-- The diagonal pivot recurrence at scalar coordinate 3 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence3 : type_of% (pivotRecurrence (1, 1)) := pivotRecurrence (1, 1)

/-- The lower-column recurrence at scalar coordinate 3 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence3 : type_of% (lowerRecurrence (1, 1)) := lowerRecurrence (1, 1)

/-- The diagonal pivot recurrence at scalar coordinate 4 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence4 : type_of% (pivotRecurrence (2, 0)) := pivotRecurrence (2, 0)

/-- The lower-column recurrence at scalar coordinate 4 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence4 : type_of% (lowerRecurrence (2, 0)) := lowerRecurrence (2, 0)

/-- The diagonal pivot recurrence at scalar coordinate 5 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence5 : type_of% (pivotRecurrence (2, 1)) := pivotRecurrence (2, 1)

/-- The lower-column recurrence at scalar coordinate 5 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence5 : type_of% (lowerRecurrence (2, 1)) := lowerRecurrence (2, 1)

/-- The diagonal pivot recurrence at scalar coordinate 6 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence6 : type_of% (pivotRecurrence (3, 0)) := pivotRecurrence (3, 0)

/-- The lower-column recurrence at scalar coordinate 6 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence6 : type_of% (lowerRecurrence (3, 0)) := lowerRecurrence (3, 0)

/-- The diagonal pivot recurrence at scalar coordinate 7 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence7 : type_of% (pivotRecurrence (3, 1)) := pivotRecurrence (3, 1)

/-- The lower-column recurrence at scalar coordinate 7 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence7 : type_of% (lowerRecurrence (3, 1)) := lowerRecurrence (3, 1)

/-- The diagonal pivot recurrence at scalar coordinate 8 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence8 : type_of% (pivotRecurrence (4, 0)) := pivotRecurrence (4, 0)

/-- The lower-column recurrence at scalar coordinate 8 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence8 : type_of% (lowerRecurrence (4, 0)) := lowerRecurrence (4, 0)

/-- The diagonal pivot recurrence at scalar coordinate 9 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence9 : type_of% (pivotRecurrence (4, 1)) := pivotRecurrence (4, 1)

/-- The lower-column recurrence at scalar coordinate 9 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence9 : type_of% (lowerRecurrence (4, 1)) := lowerRecurrence (4, 1)

/-- The diagonal pivot recurrence at scalar coordinate 10 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence10 : type_of% (pivotRecurrence (5, 0)) := pivotRecurrence (5, 0)

/-- The lower-column recurrence at scalar coordinate 10 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence10 : type_of% (lowerRecurrence (5, 0)) := lowerRecurrence (5, 0)

/-- The diagonal pivot recurrence at scalar coordinate 11 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence11 : type_of% (pivotRecurrence (5, 1)) := pivotRecurrence (5, 1)

/-- The lower-column recurrence at scalar coordinate 11 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence11 : type_of% (lowerRecurrence (5, 1)) := lowerRecurrence (5, 1)

/-- The diagonal pivot recurrence at scalar coordinate 12 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence12 : type_of% (pivotRecurrence (6, 0)) := pivotRecurrence (6, 0)

/-- The lower-column recurrence at scalar coordinate 12 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence12 : type_of% (lowerRecurrence (6, 0)) := lowerRecurrence (6, 0)

/-- The diagonal pivot recurrence at scalar coordinate 13 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence13 : type_of% (pivotRecurrence (6, 1)) := pivotRecurrence (6, 1)

/-- The lower-column recurrence at scalar coordinate 13 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence13 : type_of% (lowerRecurrence (6, 1)) := lowerRecurrence (6, 1)

/-- The diagonal pivot recurrence at scalar coordinate 14 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence14 : type_of% (pivotRecurrence (7, 0)) := pivotRecurrence (7, 0)

/-- The lower-column recurrence at scalar coordinate 14 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence14 : type_of% (lowerRecurrence (7, 0)) := lowerRecurrence (7, 0)

/-- The diagonal pivot recurrence at scalar coordinate 15 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence15 : type_of% (pivotRecurrence (7, 1)) := pivotRecurrence (7, 1)

/-- The lower-column recurrence at scalar coordinate 15 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence15 : type_of% (lowerRecurrence (7, 1)) := lowerRecurrence (7, 1)

/-- The diagonal pivot recurrence at scalar coordinate 16 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence16 : type_of% (pivotRecurrence (8, 0)) := pivotRecurrence (8, 0)

/-- The lower-column recurrence at scalar coordinate 16 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence16 : type_of% (lowerRecurrence (8, 0)) := lowerRecurrence (8, 0)

/-- The diagonal pivot recurrence at scalar coordinate 17 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence17 : type_of% (pivotRecurrence (8, 1)) := pivotRecurrence (8, 1)

/-- The lower-column recurrence at scalar coordinate 17 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence17 : type_of% (lowerRecurrence (8, 1)) := lowerRecurrence (8, 1)

/-- Every computed rational LDL pivot of the upper-endpoint matrix `candidateK` is strictly
greater than `1 / 10000000`. -/
theorem candidate_positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD _
    pivotRecurrence lowerRecurrence ?_
  decide +kernel

end ADMM.FiniteMemory.Reconstruction.Pilot
