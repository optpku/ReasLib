/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.History
import Mathlib.Tactic.Ring

/-!
# First moments of rational lag weights

A finite list of rational weights can be collected by ADMM block and signed lag,
adding repeated entries. If each lag is nonzero and its magnitude is within the
history length, the distance-weighted sum of backward coefficients minus forward
coefficients equals the negative of the list's signed first moment.
-/

@[expose] public section

open scoped BigOperators

namespace ADMM.RefinedEndpoint.Data

/-- An exact rational weight for a signed integer lag in a finite-memory ADMM block. -/
structure LagWeight where
  block : ADMM.FiniteMemory.Block
  lag : ℤ
  coefficient : ℚ

end ADMM.RefinedEndpoint.Data

namespace ADMM.UnitCircle.Concrete

open ADMM.FiniteMemory (Block)
open ADMM.RefinedEndpoint.Data (LagWeight)

/-- A lookup on an arbitrary finite rational input list. -/
def coefficientFrom (xs : List LagWeight) (b : Block) (j : ℤ) : ℚ :=
  ((xs.filter (fun e ↦ decide (e.block = b ∧ e.lag = j))).map
    LagWeight.coefficient).sum

/-- A head entry adds its coefficient to the lookup exactly when its block and lag match. -/
theorem coefficientFrom_cons (e : LagWeight) (xs : List LagWeight) (b : Block) (j : ℤ) :
    coefficientFrom (e :: xs) b j =
      (if e.block = b ∧ e.lag = j then e.coefficient else 0) + coefficientFrom xs b j := by
  by_cases h : e.block = b ∧ e.lag = j <;> simp [coefficientFrom, h]

end ADMM.UnitCircle.Concrete

namespace ADMM.RefinedEndpoint.Data.LagWeight

open ADMM.FiniteMemory (Block)
open ADMM.UnitCircle.Concrete (coefficientFrom coefficientFrom_cons)

/-- The contribution of a weighted lag to a signed moment is its lag times its coefficient. -/
def signedContribution (e : LagWeight) : ℚ :=
  (e.lag : ℚ) * e.coefficient

/-- The moment after collecting coefficients by their signed lag. -/
def firstMoment (n : ℕ) (xs : List LagWeight) (b : Block) : ℚ :=
  ∑ i : Fin n, (i.val + 1 : ℚ) *
    (coefficientFrom xs b (-(i.val + 1 : ℤ)) - coefficientFrom xs b (i.val + 1 : ℤ))

/-- The signed moment before coefficients are collected. -/
def signedMoment (xs : List LagWeight) (b : Block) : ℚ :=
  ((xs.filter (fun e ↦ decide (e.block = b))).map
    signedContribution).sum

/-- A head entry adds its lag times its coefficient to the signed moment exactly when its block matches. -/
theorem signedMoment_cons (e : LagWeight) (xs : List LagWeight) (b : Block) :
    signedMoment (e :: xs) b =
      (if e.block = b then (e.lag : ℚ) * e.coefficient else 0) + signedMoment xs b := by
  by_cases h : e.block = b <;> simp [signedMoment, signedContribution, h]

/-- A negative lag contributes its positive distance times the coefficient. -/
private theorem lagBasis_negative {n : ℕ} (j : Fin n) (c : ℚ) :
    (∑ i : Fin n, (i.val + 1 : ℚ) *
      ((if -(j.val + 1 : ℤ) = -(i.val + 1 : ℤ) then c else 0) -
        (if -(j.val + 1 : ℤ) = (i.val + 1 : ℤ) then c else 0))) =
      (j.val + 1 : ℚ) * c := by
  rw [Finset.sum_eq_single j]
  · have h : -(j.val + 1 : ℤ) ≠ (j.val + 1 : ℤ) := by omega
    rw [ite_eq_left rfl, ite_eq_right h, sub_zero]
  · intro i _ hij
    have hneg : -(j.val + 1 : ℤ) ≠ -(i.val + 1 : ℤ) := by
      intro h
      apply hij
      apply Fin.ext
      omega
    have hpos : -(j.val + 1 : ℤ) ≠ (i.val + 1 : ℤ) := by omega
    rw [ite_eq_right hneg, ite_eq_right hpos, sub_self, mul_zero]
  · simp

/-- A positive lag contributes minus its distance times the coefficient. -/
private theorem lagBasis_positive {n : ℕ} (j : Fin n) (c : ℚ) :
    (∑ i : Fin n, (i.val + 1 : ℚ) *
      ((if (j.val + 1 : ℤ) = -(i.val + 1 : ℤ) then c else 0) -
        (if (j.val + 1 : ℤ) = (i.val + 1 : ℤ) then c else 0))) =
      -(j.val + 1 : ℚ) * c := by
  rw [Finset.sum_eq_single j]
  · have h : (j.val + 1 : ℤ) ≠ -(j.val + 1 : ℤ) := by omega
    rw [ite_eq_right h, ite_eq_left rfl]
    ring
  · intro i _ hij
    have hpos : (j.val + 1 : ℤ) ≠ (i.val + 1 : ℤ) := by
      intro h
      apply hij
      apply Fin.ext
      omega
    have hneg : (j.val + 1 : ℤ) ≠ -(i.val + 1 : ℤ) := by omega
    rw [ite_eq_right hneg, ite_eq_right hpos, sub_self, mul_zero]
  · simp

/-- Collecting one nonzero lag within the history range gives the negative of its
signed lag times its coefficient. -/
private theorem lagBasis_sum {n : ℕ} (j : ℤ) (c : ℚ)
    (hj : 0 < j.natAbs) (hn : j.natAbs ≤ n) :
    (∑ i : Fin n, (i.val + 1 : ℚ) *
      ((if j = -(i.val + 1 : ℤ) then c else 0) -
        (if j = (i.val + 1 : ℤ) then c else 0))) = -(j : ℚ) * c := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => simp at hj
    | succ k =>
      change k + 1 ≤ n at hn
      have hk : k < n := by omega
      simpa using lagBasis_positive (⟨k, hk⟩ : Fin n) c
  | negSucc k =>
    have hk : k < n := by simpa using hn
    simpa [Int.negSucc_eq] using lagBasis_negative (⟨k, hk⟩ : Fin n) c

/-- For a list of nonzero lags of magnitude at most `n`, the collected backward-minus-forward
moment is the negative of the raw signed moment. Each entry in the block contributes
through exactly one finite-sum index. -/
theorem firstMoment_eq_neg_signedMoment (n : ℕ) (xs : List LagWeight) (b : Block)
    (hrange : ∀ e ∈ xs, 0 < e.lag.natAbs ∧ e.lag.natAbs ≤ n) :
    firstMoment n xs b = -signedMoment xs b := by
  induction xs with
  | nil => simp [firstMoment, signedMoment, coefficientFrom]
  | cons e xs ih =>
    have he := hrange e (List.mem_cons_self)
    have hxs : ∀ a ∈ xs, 0 < a.lag.natAbs ∧ a.lag.natAbs ≤ n :=
      fun a ha ↦ hrange a (List.mem_cons_of_mem e ha)
    have hsplit : firstMoment n (e :: xs) b =
        (∑ i : Fin n, (i.val + 1 : ℚ) *
          ((if e.block = b ∧ e.lag = -(i.val + 1 : ℤ) then e.coefficient else 0) -
            (if e.block = b ∧ e.lag = (i.val + 1 : ℤ) then e.coefficient else 0))) +
          firstMoment n xs b := by
      simp only [firstMoment, coefficientFrom_cons]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, ih hxs, signedMoment_cons]
    by_cases hb : e.block = b
    · simp only [hb, true_and, ite_true]
      rw [lagBasis_sum e.lag e.coefficient he.1 he.2]
      ring
    · simp [hb]

end ADMM.RefinedEndpoint.Data.LagWeight
