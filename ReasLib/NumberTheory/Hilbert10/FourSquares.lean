/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeAlgebra

/-!
# Reducing natural polynomial solvability to integer solvability

The four-square transformation squares the original polynomial and adds a
squared constraint for each original variable. Each constraint makes that
variable equal to a sum of four squares at any integer zero, so the original
coordinates are nonnegative. Conversely, Lagrange's four-square theorem supplies
the auxiliary witnesses for each coordinate of a natural-number zero.

The transformed polynomial is therefore solvable over the integers exactly
when the original is solvable over the natural numbers. For a polynomial of
arity `n`, the transformed code has arity at most `5 * n`.
-/

@[expose] public section

namespace Hilbert10

namespace PolynomialCode


/-- The sum of four squares drawn from variable `i`'s witness block. -/
def fourSq (n i : ℕ) : PolynomialCode :=
  add (add (npow (X (n + 4 * i)) 2) (npow (X (n + 4 * i + 1)) 2))
    (add (npow (X (n + 4 * i + 2)) 2) (npow (X (n + 4 * i + 3)) 2))

/-- The constraint forcing `xᵢ` to equal a sum of four squares, as a square so that it is
nonnegative over `ℤ`. -/
def fourSqConstraint (n i : ℕ) : PolynomialCode :=
  npow (add (X i) (neg (fourSq n i))) 2

/-- The four-square transformation adds to the square of `p` a squared constraint for
each original variable, forcing that variable to equal the sum of squares of its four
consecutive witness variables at any integer zero. -/
def fourSquares (p : PolynomialCode) : PolynomialCode :=
  add (npow p 2)
    (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero)

/-! ### Evaluation -/

/-- Evaluation distributes over a folded sum of polynomial codes. -/
theorem evalInt_foldr_add {α : Type*} (l : List α) (f : α → PolynomialCode) (y : List ℤ) :
    evalInt ((l.map f).foldr add zero) y = (l.map fun i => evalInt (f i) y).sum := by
  induction l with
  | nil => simp [zero]
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, evalInt_add, ih, List.sum_cons]

/-- Evaluation of the four-square witness block. -/
@[simp] theorem evalInt_fourSq (n i : ℕ) (y : List ℤ) :
    evalInt (fourSq n i) y
      = (y.getD (n + 4 * i) 0) ^ 2 + (y.getD (n + 4 * i + 1) 0) ^ 2
        + ((y.getD (n + 4 * i + 2) 0) ^ 2 + (y.getD (n + 4 * i + 3) 0) ^ 2) := by
  simp [fourSq]

/-- Evaluation of a squared four-square equality constraint. -/
@[simp] theorem evalInt_fourSqConstraint (n i : ℕ) (y : List ℤ) :
    evalInt (fourSqConstraint n i) y
      = (y.getD i 0 - evalInt (fourSq n i) y) ^ 2 := by
  simp only [fourSqConstraint, evalInt_npow, evalInt_add, evalInt_neg, evalInt_X]
  ring

/-- The value of the transformed code: the original squared, plus one square per variable. -/
theorem evalInt_fourSquares (p : PolynomialCode) (y : List ℤ) :
    evalInt (fourSquares p) y
      = (evalInt p y) ^ 2
        + ((List.range p.arity).map fun i =>
            (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum := by
  simp only [fourSquares, evalInt_add, evalInt_npow, evalInt_foldr_add,
    evalInt_fourSqConstraint]

/-! ### The square argument, packaged once

Everything about sums of squares happens here, so neither direction of the root equivalence has
to repeat it. -/

/-- Every integer square is nonnegative. -/
theorem sq_nonneg' (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [pow_two, ← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

/-- An integer whose square is zero is zero. -/
theorem sq_eq_zero' {a : ℤ} (h : a ^ 2 = 0) : a = 0 := by
  by_contra hne
  rw [pow_two] at h
  exact mul_ne_zero hne hne h

/-- A list of nonnegative integers has nonnegative sum. -/
theorem list_sum_nonneg : ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: as, h => by
    have hrec := list_sum_nonneg (l := as) fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.sum_cons]
    omega

/-- Every term of a nonnegative integer list with zero sum is zero. -/
theorem sum_eq_zero_of_nonneg : ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → l.sum = 0 →
    ∀ x ∈ l, x = 0
  | [], _, _ => by simp
  | a :: as, h, hs => by
    have ha : 0 ≤ a := h a (by simp)
    have has : 0 ≤ as.sum := list_sum_nonneg fun x hx => h x (by simp [hx])
    have hsum : a + as.sum = 0 := by simpa using hs
    have ha0 : a = 0 := by omega
    have has0 : as.sum = 0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha0
    · exact sum_eq_zero_of_nonneg (fun z hz => h z (by simp [hz])) has0 x hx'

/-- The sum of the four squares in the witness block for variable `i` is nonnegative
under any integer assignment. -/
theorem evalInt_fourSq_nonneg (n i : ℕ) (y : List ℤ) : 0 ≤ evalInt (fourSq n i) y := by
  rw [evalInt_fourSq]
  have h1 := sq_nonneg' (y.getD (n + 4 * i) 0)
  have h2 := sq_nonneg' (y.getD (n + 4 * i + 1) 0)
  have h3 := sq_nonneg' (y.getD (n + 4 * i + 2) 0)
  have h4 := sq_nonneg' (y.getD (n + 4 * i + 3) 0)
  omega

/-- **The transformed code vanishes exactly when the original does and every constraint holds.**
A sum of squares over `ℤ` is zero only if every square is. -/
theorem evalInt_fourSquares_eq_zero_iff (p : PolynomialCode) (y : List ℤ) :
    evalInt (fourSquares p) y = 0 ↔
      evalInt p y = 0 ∧
        ∀ i < p.arity, y.getD i 0 = evalInt (fourSq p.arity i) y := by
  rw [evalInt_fourSquares]
  constructor
  · intro h
    have hsq : (0 : ℤ) ≤ (evalInt p y) ^ 2 := sq_nonneg' _
    have hterms : ∀ z ∈ (List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2, (0 : ℤ) ≤ z := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
      exact sq_nonneg' _
    have hsum : (0 : ℤ) ≤ ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum := list_sum_nonneg hterms
    have h1 : (evalInt p y) ^ 2 = 0 := by omega
    have h2 : ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum = 0 := by omega
    refine ⟨sq_eq_zero' h1, fun i hi => ?_⟩
    have hmem : (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2 ∈
        (List.range p.arity).map fun i => (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2 :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have := sum_eq_zero_of_nonneg hterms h2 _ hmem
    have hz : y.getD i 0 - evalInt (fourSq p.arity i) y = 0 := sq_eq_zero' this
    omega
  · rintro ⟨hp, hc⟩
    rw [hp]
    have : ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2) = (List.range p.arity).map fun _ => 0 := by
      refine List.map_congr_left fun i hi => ?_
      rw [hc i (List.mem_range.mp hi)]
      ring
    rw [this]
    simp

/-! ### Arity -/

/-- Arity is bounded by the final index used by a four-square witness block. -/
theorem arity_fourSq_le (n i : ℕ) : (fourSq n i).arity ≤ n + 4 * i + 4 := by
  have h : ∀ k : ℕ, (npow (X k) 2).arity ≤ k + 1 := fun k =>
    le_trans (arity_npow_le _ 2) (by simp)
  simp only [fourSq, arity_add, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)

/-- Arity bound for a four-square equality constraint. -/
theorem arity_fourSqConstraint_le (n i : ℕ) :
    (fourSqConstraint n i).arity ≤ max (i + 1) (n + 4 * i + 4) := by
  refine le_trans (arity_npow_le _ 2) ?_
  simp only [arity_add, arity_neg, arity_X, max_le_iff]
  exact ⟨le_max_left _ _, le_trans (arity_fourSq_le n i) (le_max_right _ _)⟩

/-- A folded sum of codes has arity bounded by a common bound on its terms. -/
theorem arity_foldr_add_le {α : Type*} (l : List α) (f : α → PolynomialCode) (m : ℕ)
    (h : ∀ a ∈ l, (f a).arity ≤ m) : (((l.map f).foldr add zero)).arity ≤ m := by
  induction l with
  | nil => simp [zero, arity]
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, arity_add, max_le_iff]
    exact ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩

/-- The four-square transformation has arity at most five times the original arity,
accounting for the original variables and four witness variables per original variable. -/
theorem arity_fourSquares_le (p : PolynomialCode) : (fourSquares p).arity ≤ 5 * p.arity := by
  simp only [fourSquares, arity_add, max_le_iff]
  refine ⟨le_trans (arity_npow_le _ 2) (by omega), ?_⟩
  refine arity_foldr_add_le _ _ _ fun i hi => ?_
  have hi' : i < p.arity := by simpa using hi
  refine le_trans (arity_fourSqConstraint_le p.arity i) ?_
  simp only [max_le_iff]
  omega

end PolynomialCode

open PolynomialCode

/-- A polynomial code has a natural root if and only if its four-square transformation
has an integer root. The transformation keeps the original variables and constrains each
to equal a sum of four integer squares. -/
theorem natSolvable_iff_intSolvable_fourSquares (p : PolynomialCode) :
    NatSolvable p ↔ IntSolvable (fourSquares p) := by
  set n := p.arity with hn
  constructor
  · rintro hp
    obtain ⟨x, hxlen, hx⟩ := (natSolvable_iff_arity p).mp hp
    -- Lagrange supplies four witnesses for every coordinate
    choose a b c d hw using fun i : ℕ => Nat.sum_four_squares (x.getD i 0)
    set w : ℕ → ℕ := fun k =>
      if k % 4 = 0 then a (k / 4) else if k % 4 = 1 then b (k / 4)
      else if k % 4 = 2 then c (k / 4) else d (k / 4) with hwdef
    refine ⟨x.map (Nat.cast : ℕ → ℤ)
        ++ (List.range (4 * n)).map fun k => ((w k : ℕ) : ℤ), ?_⟩
    set y : List ℤ := x.map (Nat.cast : ℕ → ℤ)
      ++ (List.range (4 * n)).map fun k => ((w k : ℕ) : ℤ) with hy
    have hfirst : (x.map (Nat.cast : ℕ → ℤ)).length = n := by
      simp only [List.length_map, hxlen, hn]
    -- the original block
    have hx0 : ∀ i < n, y.getD i 0 = ((x.getD i 0 : ℕ) : ℤ) := by
      intro i hi
      rw [hy, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        ← List.getD_eq_getElem?_getD, getD_map_natCast]
    -- the interleaved witness block, stated only at `n + (4 * i + r)`
    have hacc : ∀ i r : ℕ, i < n → r < 4 →
        y.getD (n + (4 * i + r)) 0 = ((w (4 * i + r) : ℕ) : ℤ) := by
      intro i r hi hr
      have hlt : 4 * i + r < 4 * n := by omega
      rw [hy, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (x.map (Nat.cast : ℕ → ℤ)).length ≤ n + (4 * i + r))]
      rw [hfirst, show n + (4 * i + r) - n = 4 * i + r from by omega,
        List.getElem?_map, List.getElem?_range hlt]
      simp
    refine (evalInt_fourSquares_eq_zero_iff p y).mpr ⟨?_, fun i hi => ?_⟩
    · -- `p` only reads the first block
      have : evalInt p y = evalInt p (x.map (Nat.cast : ℕ → ℤ)) := by
        rw [hy]
        exact evalInt_append_of_arity_le (by rw [hfirst]) _
      rw [this, evalInt_map_natCast, hx]
    · -- each constraint holds by Lagrange
      have e0 := hacc i 0 hi (by omega)
      have e1 := hacc i 1 hi (by omega)
      have e2 := hacc i 2 hi (by omega)
      have e3 := hacc i 3 hi (by omega)
      have hw0 : w (4 * i + 0) = a i := by simp [hwdef]
      have hw1 : w (4 * i + 1) = b i := by
        have hm : (4 * i + 1) % 4 = 1 := by omega
        have hd : (4 * i + 1) / 4 = i := by omega
        simp [hwdef, hm, hd]
      have hw2 : w (4 * i + 2) = c i := by
        have hm : (4 * i + 2) % 4 = 2 := by omega
        have hd : (4 * i + 2) / 4 = i := by omega
        simp [hwdef, hm, hd]
      have hw3 : w (4 * i + 3) = d i := by
        have hm : (4 * i + 3) % 4 = 3 := by omega
        have hd : (4 * i + 3) / 4 = i := by omega
        simp [hwdef, hm, hd]
      rw [hx0 i hi, evalInt_fourSq,
        show n + 4 * i + 3 = n + (4 * i + 3) from by omega,
        show n + 4 * i + 2 = n + (4 * i + 2) from by omega,
        show n + 4 * i + 1 = n + (4 * i + 1) from by omega,
        show n + 4 * i = n + (4 * i + 0) from by omega,
        e0, e1, e2, e3, hw0, hw1, hw2, hw3, ← hw i]
      push_cast
      ring
  · rintro ⟨y₀, hy₀⟩
    -- normalise to the full arity bound, then split off the first block
    obtain ⟨y, hylen, hyval⟩ :=
      exists_length_eq_evalInt_eq (fourSquares p) y₀ (arity_fourSquares_le p)
    have hzero : evalInt (fourSquares p) y = 0 := by rw [hyval, hy₀]
    obtain ⟨hp, hc⟩ := (evalInt_fourSquares_eq_zero_iff p y).mp hzero
    have hnonneg : ∀ i < n, 0 ≤ y.getD i 0 := by
      intro i hi
      rw [hc i hi]
      exact evalInt_fourSq_nonneg _ _ _
    refine (natSolvable_iff_arity p).mpr ⟨(y.take n).map Int.toNat, ?_, ?_⟩
    · simp only [List.length_map, List.length_take, hylen]
      omega
    have hcast : ((y.take n).map Int.toNat).map (Nat.cast : ℕ → ℤ) = y.take n := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < n := by
        simp only [List.length_take, hylen] at h2
        omega
      have := hnonneg i hi
      simp only [List.getElem_map, List.getElem_take]
      have hy0 : y.getD i 0 = y[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      rw [hy0] at this
      omega
    rw [eval_eq_evalInt, hcast]
    have hsplit : evalInt p (y.take n) = evalInt p y := by
      have harity : p.arity ≤ (y.take n).length := by
        simp only [List.length_take, hylen]
        omega
      have := evalInt_append_of_arity_le (p := p) (x := y.take n) harity (y.drop n)
      rw [List.take_append_drop] at this
      exact this.symm
    rw [hsplit, hp]

end Hilbert10
