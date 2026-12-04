/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact LDL pivots for the fourth certificate's lower endpoint

The tabulated diagonal pivots and strict lower columns satisfy the unpivoted
LDL recurrences in scalar coordinate order. Each step subtracts contributions
from earlier columns weighted by their pivots. The verified recurrence gives
the candidate lower matrix a uniform pivot bound of `1 / 10000000`.
-/

public section

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

/-- LDL pivot recurrence at scalar coordinate 0, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 0 for rows of strictly greater rank. -/
theorem lower_column_recurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 1, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 1 for rows of strictly greater rank. -/
theorem lower_column_recurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 2, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 2 for rows of strictly greater rank. -/
theorem lower_column_recurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 3, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 3 for rows of strictly greater rank. -/
theorem lower_column_recurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 4, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 4 for rows of strictly greater rank. -/
theorem lower_column_recurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 5, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 5 for rows of strictly greater rank. -/
theorem lower_column_recurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 6, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 6 for rows of strictly greater rank. -/
theorem lower_column_recurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 7, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 7 for rows of strictly greater rank. -/
theorem lower_column_recurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 8, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 8 for rows of strictly greater rank. -/
theorem lower_column_recurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 9, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 9 for rows of strictly greater rank. -/
theorem lower_column_recurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 10, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 10 for rows of strictly greater rank. -/
theorem lower_column_recurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 11, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 11 for rows of strictly greater rank. -/
theorem lower_column_recurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 12, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 12 for rows of strictly greater rank. -/
theorem lower_column_recurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 13, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 13 for rows of strictly greater rank. -/
theorem lower_column_recurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 14, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 14 for rows of strictly greater rank. -/
theorem lower_column_recurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 15, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 15 for rows of strictly greater rank. -/
theorem lower_column_recurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 16, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 16 for rows of strictly greater rank. -/
theorem lower_column_recurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL pivot recurrence at scalar coordinate 17, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- LDL lower-column recurrence at scalar coordinate 17 for rows of strictly greater rank. -/
theorem lower_column_recurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the lower-endpoint candidate matrix is strictly
greater than `1 / 10000000`. -/
theorem candidate_positivePivots : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD
  · intro i
    fin_cases i
    · exact pivot_recurrence0
    · exact pivot_recurrence1
    · exact pivot_recurrence2
    · exact pivot_recurrence3
    · exact pivot_recurrence4
    · exact pivot_recurrence5
    · exact pivot_recurrence6
    · exact pivot_recurrence7
    · exact pivot_recurrence8
    · exact pivot_recurrence9
    · exact pivot_recurrence10
    · exact pivot_recurrence11
    · exact pivot_recurrence12
    · exact pivot_recurrence13
    · exact pivot_recurrence14
    · exact pivot_recurrence15
    · exact pivot_recurrence16
    · exact pivot_recurrence17
  · intro i j h
    fin_cases i
    · exact lower_column_recurrence0 j h
    · exact lower_column_recurrence1 j h
    · exact lower_column_recurrence2 j h
    · exact lower_column_recurrence3 j h
    · exact lower_column_recurrence4 j h
    · exact lower_column_recurrence5 j h
    · exact lower_column_recurrence6 j h
    · exact lower_column_recurrence7 j h
    · exact lower_column_recurrence8 j h
    · exact lower_column_recurrence9 j h
    · exact lower_column_recurrence10 j h
    · exact lower_column_recurrence11 j h
    · exact lower_column_recurrence12 j h
    · exact lower_column_recurrence13 j h
    · exact lower_column_recurrence14 j h
    · exact lower_column_recurrence15 j h
    · exact lower_column_recurrence16 j h
    · exact lower_column_recurrence17 j h
  · intro i
    fin_cases i <;> norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower
