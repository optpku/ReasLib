/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateLookups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
set_option linter.unusedSimpArgs false

namespace ADMM.FiniteMemory.Reconstruction.Pilot

/-- The diagonal pivot recurrence at scalar coordinate 0 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 0 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 1 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 1 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 2 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 2 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 3 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 3 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 4 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 4 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 5 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 5 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 6 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 6 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 7 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 7 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 8 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 8 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 9 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 9 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 10 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 10 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 11 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 11 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 12 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 12 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 13 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 13 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 14 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 14 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 15 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 15 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 16 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 16 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The diagonal pivot recurrence at scalar coordinate 17 subtracts the contributions of all
earlier coordinates from the corresponding diagonal entry of `candidateK`. -/
theorem pivotRecurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The lower-column recurrence at scalar coordinate 17 expresses the entry of `candidateL`
for any row of strictly greater coordinate rank. -/
theorem lowerRecurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the upper-endpoint matrix `candidateK` is strictly
greater than `1 / 10000000`. -/
theorem candidate_positivePivots : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
  · intro i
    fin_cases i
    · exact pivotRecurrence0
    · exact pivotRecurrence1
    · exact pivotRecurrence2
    · exact pivotRecurrence3
    · exact pivotRecurrence4
    · exact pivotRecurrence5
    · exact pivotRecurrence6
    · exact pivotRecurrence7
    · exact pivotRecurrence8
    · exact pivotRecurrence9
    · exact pivotRecurrence10
    · exact pivotRecurrence11
    · exact pivotRecurrence12
    · exact pivotRecurrence13
    · exact pivotRecurrence14
    · exact pivotRecurrence15
    · exact pivotRecurrence16
    · exact pivotRecurrence17
  · intro i j h
    fin_cases i
    · exact lowerRecurrence0 j h
    · exact lowerRecurrence1 j h
    · exact lowerRecurrence2 j h
    · exact lowerRecurrence3 j h
    · exact lowerRecurrence4 j h
    · exact lowerRecurrence5 j h
    · exact lowerRecurrence6 j h
    · exact lowerRecurrence7 j h
    · exact lowerRecurrence8 j h
    · exact lowerRecurrence9 j h
    · exact lowerRecurrence10 j h
    · exact lowerRecurrence11 j h
    · exact lowerRecurrence12 j h
    · exact lowerRecurrence13 j h
    · exact lowerRecurrence14 j h
    · exact lowerRecurrence15 j h
    · exact lowerRecurrence16 j h
    · exact lowerRecurrence17 j h
  · intro i
    fin_cases i <;>
      norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.Pilot
