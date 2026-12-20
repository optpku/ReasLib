/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Diagonal rescaling on the natural numbers

`Nat.diagonalThresholdEnvelope` replaces arbitrary natural-number thresholds by a
nondecreasing sequence that dominates the thresholds and their indices.
`Nat.diagonalRescaling` takes one plus the greatest index whose envelope has been reached,
with a default index of zero. The resulting positive sequence is nondecreasing and
tends to infinity, and its chosen index satisfies the original threshold once the
zeroth envelope has been reached.
-/

@[expose] public section

open Filter

namespace Nat

/-- The recursive envelope of a threshold function dominates both the
original thresholds and the index, so it can drive a diagonal `Nat.findGreatest` construction. -/
def diagonalThresholdEnvelope (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (k + 1) (max (N (k + 1)) (diagonalThresholdEnvelope N k))

/-- The threshold envelope is monotone. -/
lemma diagonalThresholdEnvelope_mono (N : ℕ → ℕ) :
    Monotone (diagonalThresholdEnvelope N) := by
  intro n m hnm
  induction hnm with
  | refl =>
      rfl
  | @step m hnm ih =>
      -- Each recursive step keeps the previous envelope value as one of the `max` entries.
      exact le_trans ih <| le_trans (le_max_right _ _) (le_max_right _ _)

/-- Every index is bounded by its threshold envelope. -/
lemma le_diagonalThresholdEnvelope (N : ℕ → ℕ) (k : ℕ) :
    k ≤ diagonalThresholdEnvelope N k := by
  induction k with
  | zero =>
      exact Nat.zero_le _
  | succ k ih =>
      -- The recursive definition inserts `k + 1` as the leading `max` entry.
      exact le_max_left _ _

/-- The threshold envelope also dominates the original threshold
function. -/
lemma threshold_le_diagonalThresholdEnvelope (N : ℕ → ℕ) (k : ℕ) :
    N k ≤ diagonalThresholdEnvelope N k := by
  cases k with
  | zero =>
      rfl
  | succ k =>
      -- The recursive step inserts the new threshold as one of the `max` entries.
      exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- The greatest index at most `n` whose threshold envelope is at most `n`, with a default
index of zero, shifted by one to keep every rescaling factor positive. -/
def diagonalRescaling (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ diagonalThresholdEnvelope N k ≤ n) n + 1

/-- The diagonal rescaling sequence is monotone. -/
lemma diagonalRescaling_mono (N : ℕ → ℕ) : Monotone (diagonalRescaling N) := by
  intro n m hnm
  -- Increase both the predicate and the search range in the `Nat.findGreatest` term.
  apply Nat.succ_le_succ
  exact Nat.findGreatest_mono
    (P := fun k ↦ diagonalThresholdEnvelope N k ≤ n)
    (Q := fun k ↦ diagonalThresholdEnvelope N k ≤ m)
    (fun k hk ↦ le_trans hk hnm) hnm

/-- Once the zeroth envelope value lies below `n`, the diagonal
rescaling index chosen at `n` still satisfies the envelope predicate. -/
lemma diagonalRescaling_spec (N : ℕ → ℕ) {n : ℕ}
    (hn : diagonalThresholdEnvelope N 0 ≤ n) :
    diagonalThresholdEnvelope N (diagonalRescaling N n - 1) ≤ n := by
  -- The zeroth envelope value supplies the witness needed to read back the `findGreatest`
  -- predicate at the selected index.
  have hfind :
      diagonalThresholdEnvelope N
          (Nat.findGreatest (fun k ↦ diagonalThresholdEnvelope N k ≤ n) n) ≤ n :=
    Nat.findGreatest_spec
      (P := fun k ↦ diagonalThresholdEnvelope N k ≤ n)
      (m := 0) (Nat.zero_le n) hn
  simpa [diagonalRescaling]

/-- Evaluating the diagonal rescaling at the envelope point for `k`
produces a scale at least `k + 1`. -/
lemma succ_le_diagonalRescaling_at_threshold (N : ℕ → ℕ) (k : ℕ) :
    k + 1 ≤ diagonalRescaling N (diagonalThresholdEnvelope N k) := by
  -- At the envelope point for `k`, the predicate used by `Nat.findGreatest` already holds at `k`.
  apply Nat.succ_le_succ
  exact Nat.le_findGreatest
    (P := fun j ↦ diagonalThresholdEnvelope N j ≤ diagonalThresholdEnvelope N k)
    (le_diagonalThresholdEnvelope N k)
    (le_rfl : diagonalThresholdEnvelope N k ≤ diagonalThresholdEnvelope N k)

/-- The diagonal rescaling tends to infinity. -/
lemma tendsto_diagonalRescaling_atTop (N : ℕ → ℕ) :
    Tendsto (diagonalRescaling N) atTop atTop := by
  -- The diagonal rescaling is monotone and already reaches scale `k + 1` at the envelope point
  -- for `k`, so it is unbounded.
  refine tendsto_atTop_atTop_of_monotone (diagonalRescaling_mono N) ?_
  intro k
  refine ⟨diagonalThresholdEnvelope N k, ?_⟩
  exact le_trans (Nat.le_succ k) (succ_le_diagonalRescaling_at_threshold N k)

end Nat
