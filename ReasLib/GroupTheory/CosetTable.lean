/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.Defs
public import Mathlib.Basic.Logic.Basic
public import Mathlib.Logic.Relation

/-!
# Coset-table enumeration

A state consists of ordered tables indexed by relator words and a relation of recorded label
equations. Recorded equivalence is the equivalence closure of that relation. A row contains
an initial label and one target label per letter of its relator.

Pending rows are scheduled by scanning the tables in relator order and the labels in row order.
Reversing the label list before and after `List.dedup` retains first appearances. The two
`List.extractp` scans select the first appearing label that needs a row and then the first
relator table where no recorded-equivalent label starts a row. A step appends a completion and
records its closing equation. The terminal condition expresses row coverage in all tables.
-/

@[expose] public section

universe u

open Relation (EqvGen)
open List (finRange)

namespace CosetTable

noncomputable section

variable {α : Type u} (R : List (List α))

/-- A row in the table for the relator word `r` consists of a starting label together with one
successive target label for each letter of `r`, recorded in the same order as the letters of
`r`. Since the relator word is already the owner list parameter, the row stores only the label
data. -/
structure RelatorRow (r : List α) where
  start : ℕ
  targetLabels : List ℕ
  targetLabels_length : targetLabels.length = r.length

namespace RelatorRow

variable {r : List α}

attribute [simp] RelatorRow.targetLabels_length

/-- The full sequence of labels in a relator row, starting with the initial label. -/
def labels (row : RelatorRow r) : List ℕ :=
  row.start :: row.targetLabels

/-- A relator row has one more label than its relator word has letters. -/
@[simp] theorem labels_length (row : RelatorRow r) :
    row.labels.length = r.length + 1 := by
  simp [labels]

/-- The full label sequence of a relator row is nonempty. -/
@[simp] theorem labels_ne_nil (row : RelatorRow r) : row.labels ≠ [] := by
  simp [labels]

/-- The terminal label of a relator row. Since every row starts with its initial label, the full
label list is canonically nonempty. -/
def lastLabel (row : RelatorRow r) : ℕ :=
  row.labels.getLast row.labels_ne_nil

/-- The equation contributed by closing a newly completed relator row identifies its terminal label
with its initial label. -/
def closingEquation (row : RelatorRow r) : ℕ → ℕ → Prop :=
  fun k k' ↦ k = row.lastLabel ∧ k' = row.start

end RelatorRow

/-- A state of the coset-table algorithm consists of the current relator tables together with the
equations that have already been recorded between labels. -/
structure State where
  tables : (i : Fin R.length) → List (RelatorRow (R.get i))
  equations : ℕ → ℕ → Prop

namespace State

variable {R}

/-- Two labels are identified for the purposes of the algorithm when they are connected by a
finite chain of recorded equations. -/
def RecordedEquivalent (s : State R) : ℕ → ℕ → Prop :=
  EqvGen s.equations

/-- A label appears in the current tables when it occurs somewhere in some row of some relator
table. -/
def Appears (s : State R) (k : ℕ) : Prop :=
  ∃ i : Fin R.length, ∃ row ∈ s.tables i, k ∈ row.labels

/-- A label begins a row in the table attached to the `i`th relator when it is the first entry of
one of that table's rows. -/
def BeginsRow (s : State R) (i : Fin R.length) (k : ℕ) : Prop :=
  ∃ row ∈ s.tables i, row.start = k

/-- A label still needs a new row in the table for the `i`th relator when no recorded-equivalent
label begins a row there. -/
def NeedsNewRowInTable (s : State R) (k : ℕ) (i : Fin R.length) : Prop :=
  ¬ ∃ k', s.RecordedEquivalent k k' ∧ s.BeginsRow i k'

/-- The labels occurring anywhere in the current relator tables, with repetitions. -/
def entries (s : State R) : List ℕ :=
  (finRange R.length).flatMap fun i ↦ (s.tables i).flatMap RelatorRow.labels

/-- The labels already appearing in the current tables, listed in first-appearance order. -/
def appearingLabels (s : State R) : List ℕ :=
  let labels := s.entries.reverse
  let uniqueLabels := labels.dedup
  uniqueLabels.reverse

/-- A label still needs a new row somewhere if one of the relator tables lacks an initial row for
that label up to recorded equivalence. -/
def NeedsNewRow (s : State R) (k : ℕ) : Prop :=
  ∃ i : Fin R.length, s.NeedsNewRowInTable k i

/-- The first appearing label that still lacks a row in some relator table. -/
def firstLabelNeedingRow? (s : State R) : Option ℕ :=
  (@List.extractp _ s.NeedsNewRow (Classical.decPred _) s.appearingLabels).1

/-- For a fixed label, the first relator table in which that label still lacks a row. -/
def firstTableNeedingRow? (s : State R) (k : ℕ) : Option (Fin R.length) :=
  (@List.extractp _ (s.NeedsNewRowInTable k) (Classical.decPred _) (finRange R.length)).1

/-- The next pending task in the algorithm: choose the first appearing label still lacking a row,
then the first relator table in which that happens. -/
def nextTask? (s : State R) : Option (ℕ × Fin R.length) :=
  do
    let k ← s.firstLabelNeedingRow?
    let i ← s.firstTableNeedingRow? k
    pure (k, i)

/-- A target label is admissible in a relator row if it is recorded-equivalent to an
appearing label or does not itself appear in the current tables. -/
def RecordedOrFresh (s : State R) (k : ℕ) : Prop :=
  (∃ k', s.RecordedEquivalent k k' ∧ s.Appears k') ∨ ¬ s.Appears k

/-- A relator-word-labelled row is a valid next-row completion for the `i`th relator table
starting at `k` when it starts at `k`, and each later label supplied along the actual relator word
`R.get i` is either already represented up to recorded equivalence or is genuinely new. -/
def IsNextRow (s : State R) (k : ℕ) (i : Fin R.length) (row : RelatorRow (R.get i)) : Prop :=
  row.start = k ∧
    ∀ x ∈ row.targetLabels, s.RecordedOrFresh x

/-- Append a completed relator row to the chosen table and record the equation produced by closing
that row. -/
def recordRow (s : State R) (i : Fin R.length) (row : RelatorRow (R.get i)) : State R :=
  { tables := fun j ↦
      if h : j = i then
        h.symm ▸ (s.tables i ++ [row])
      else
        s.tables j
    equations := fun k k' ↦ s.equations k k' ∨ row.closingEquation k k' }

/-- One coset-table step chooses the first appearing label still needing a row and the first
relator table in which it needs one. It appends a relator row starting at that label, with
recorded-equivalent or fresh target labels, and records the closing equation. -/
def Step (s t : State R) : Prop :=
  ∃ k i row,
    s.nextTask? = some (k, i) ∧
      s.IsNextRow k i row ∧
      t = s.recordRow i row

/-- A coset table is terminal if every appearing label, up to recorded equivalence,
begins a row in every relator table. -/
def Terminated (s : State R) : Prop :=
  ∀ k, s.Appears k →
    ∀ i : Fin R.length, ∃ k', s.RecordedEquivalent k k' ∧ s.BeginsRow i k'

/-- A label does not need a new row in a given relator table if and only if a
recorded-equivalent label begins a row in that table. -/
theorem not_needsNewRowInTable_iff
    (s : State R) (k : ℕ) (i : Fin R.length) :
    ¬ s.NeedsNewRowInTable k i ↔
      ∃ k', s.RecordedEquivalent k k' ∧ s.BeginsRow i k' := by
  classical
  simp [NeedsNewRowInTable]

end State

end

end CosetTable
