/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LagMoments
import Mathlib.Tactic.Ring

/-!
# Reindexing finite sums over signed lags

Every nonzero signed lag of absolute value at most `n` occurs exactly once
among the positive and negative lags indexed by `Fin n`. As a result, pairing
the rational coefficient lookup for a block with any complex-valued test
function gives the same sum as evaluating each entry of that block in the
original list. Repeated entries contribute additively.
-/

public section

namespace ADMM.RefinedEndpoint.Data.LagWeight

open scoped BigOperators
open ADMM.FiniteMemory (Block)

/-- The finite two-sided lag basis selects a prescribed nonzero signed lag. -/
theorem sum_signedLag_single {n : ℕ} (j : ℤ) (a : ℂ) (φ : ℤ → ℂ)
    (hj : 0 < j.natAbs) (hn : j.natAbs ≤ n) :
    (∑ i : Fin n,
      ((if j = -(i.val + 1 : ℤ) then a else 0) * φ (-(i.val + 1 : ℤ)) +
      (if j = (i.val + 1 : ℤ) then a else 0) * φ (i.val + 1 : ℤ))) = a * φ j := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => simp at hj
    | succ k =>
      have hk : k < n := by change k + 1 ≤ n at hn; omega
      let t : Fin n := ⟨k, hk⟩
      rw [Finset.sum_eq_single t]
      · have hneg : Int.ofNat (k + 1) ≠ -(t.val + 1 : ℤ) := by dsimp [t]; omega
        have hpos : Int.ofNat (k + 1) = (t.val + 1 : ℤ) := by
          simp [t]
        rw [ite_eq_right hneg, ite_eq_left hpos, zero_mul, zero_add, ← hpos]
      · intro i _ hit
        have hpos : Int.ofNat (k + 1) ≠ (i.val + 1 : ℤ) := by
          intro h; apply hit; apply Fin.ext; change i.val = k
          change ((k + 1 : ℕ) : ℤ) = (i.val + 1 : ℤ) at h
          push_cast at h
          omega
        have hneg : Int.ofNat (k + 1) ≠ -(i.val + 1 : ℤ) := by
          change ((k + 1 : ℕ) : ℤ) ≠ -(i.val + 1 : ℤ)
          push_cast
          omega
        rw [ite_eq_right hneg, ite_eq_right hpos, zero_mul, zero_mul, add_zero]
      · simp
  | negSucc k =>
    have hk : k < n := by simpa using hn
    let t : Fin n := ⟨k, hk⟩
    rw [Finset.sum_eq_single t]
    · have hpos : Int.negSucc k ≠ (t.val + 1 : ℤ) := by dsimp [t]; omega
      have hneg : Int.negSucc k = -(t.val + 1 : ℤ) := by dsimp [t]; omega
      rw [ite_eq_left hneg, ite_eq_right hpos, zero_mul, add_zero, ← hneg]
    · intro i _ hit
      have hneg : Int.negSucc k ≠ -(i.val + 1 : ℤ) := by
        intro h; apply hit; apply Fin.ext; dsimp [t]; omega
      have hpos : Int.negSucc k ≠ (i.val + 1 : ℤ) := by omega
      rw [ite_eq_right hneg, ite_eq_right hpos, zero_mul, zero_mul, add_zero]
    · simp

/-- For an arbitrary complex test function, summing the rational coefficient lookups over
bounded nonzero signed lags equals summing the contributions of the entries in the selected block. -/
theorem sum_coefficientFrom_eq_sum_raw (n : ℕ) (xs : List LagWeight) (b : Block) (φ : ℤ → ℂ)
    (hrange : ∀ e ∈ xs, 0 < e.lag.natAbs ∧ e.lag.natAbs ≤ n) :
    (∑ i : Fin n,
      ((ADMM.UnitCircle.Concrete.coefficientFrom xs b (-(i.val + 1 : ℤ)) : ℂ) * φ (-(i.val + 1 : ℤ)) +
      (ADMM.UnitCircle.Concrete.coefficientFrom xs b (i.val + 1 : ℤ) : ℂ) * φ (i.val + 1 : ℤ))) =
      ((xs.filter (fun e ↦ decide (e.block = b))).map
        (fun e ↦ (e.coefficient : ℂ) * φ e.lag)).sum := by
  induction xs with
  | nil => simp [ADMM.UnitCircle.Concrete.coefficientFrom]
  | cons e xs ih =>
    have he := hrange e List.mem_cons_self
    have hxs : ∀ a ∈ xs, 0 < a.lag.natAbs ∧ a.lag.natAbs ≤ n :=
      fun a ha ↦ hrange a (List.mem_cons_of_mem e ha)
    have hsplit : (∑ i : Fin n,
        ((ADMM.UnitCircle.Concrete.coefficientFrom (e :: xs) b (-(i.val + 1 : ℤ)) : ℂ) * φ (-(i.val + 1 : ℤ)) +
        (ADMM.UnitCircle.Concrete.coefficientFrom (e :: xs) b (i.val + 1 : ℤ) : ℂ) * φ (i.val + 1 : ℤ))) =
      (∑ i : Fin n,
        (((if e.block = b ∧ e.lag = -(i.val + 1 : ℤ) then e.coefficient else 0 : ℚ) : ℂ) *
          φ (-(i.val + 1 : ℤ)) +
        ((if e.block = b ∧ e.lag = (i.val + 1 : ℤ) then e.coefficient else 0 : ℚ) : ℂ) *
          φ (i.val + 1 : ℤ))) +
        ∑ i : Fin n,
          ((ADMM.UnitCircle.Concrete.coefficientFrom xs b (-(i.val + 1 : ℤ)) : ℂ) * φ (-(i.val + 1 : ℤ)) +
          (ADMM.UnitCircle.Concrete.coefficientFrom xs b (i.val + 1 : ℤ) : ℂ) * φ (i.val + 1 : ℤ)) := by
      simp only [ADMM.UnitCircle.Concrete.coefficientFrom_cons, Rat.cast_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, ih hxs]
    by_cases hb : e.block = b
    · simp only [hb, true_and, apply_ite, Rat.cast_zero]
      rw [sum_signedLag_single e.lag (e.coefficient : ℂ) φ he.1 he.2]
      simp [hb]
    · simp [hb]

end ADMM.RefinedEndpoint.Data.LagWeight
