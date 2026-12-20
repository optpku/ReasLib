/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.IntegerProgramming.BinaryLiteral
public import ReasLib.Optimization.IntegerProgramming.ConflictGraph
public import ReasLib.Optimization.IntegerProgramming.ZeroOne
public import Mathlib.Tactic

/-!
# Clique inequalities for binary conflict graphs

Pairwise conflict means that at most one literal in a clique can be active at
a feasible binary point. The resulting inequality bounds the sum of literal
values by one. Expanding complemented literals moves their constant terms to
the right-hand side. If a clique contains both a variable and its complement,
every other literal in the clique has value zero at each feasible point.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 9.
-/

open scoped BigOperators

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

universe u

variable {B : Type u}

/-- The left-hand side of the clique inequality attached to a finite literal family. -/
def cliqueInequalityLhs (C : Finset (BinaryLiteral B)) (x : B → ℝ) : ℝ :=
  Finset.sum C fun l ↦
    match l with
    | .var j => x j
    | .neg j => -x j

/-- The right-hand side of the clique inequality attached to a finite literal family. -/
def cliqueInequalityRhs (C : Finset (BinaryLiteral B)) : ℝ :=
  1 - Finset.sum C (fun l ↦
    match l with
    | .var _ => (0 : ℝ)
    | .neg _ => 1)

/-- Every literal on a feasible binary point evaluates to `0` or `1`. -/
private lemma binaryLiteralValue_eq_zero_or_one_of_feasible
    (feasible : Set (B → ℝ))
    (h_binary : ∀ ⦃x : B → ℝ⦄, x ∈ feasible → is_zero_one_family x)
    {x : B → ℝ} (hx : x ∈ feasible) (l : BinaryLiteral B) :
    binaryLiteralValue x l = 0 ∨ binaryLiteralValue x l = 1 := by
  cases l with
  | var j =>
      simpa [binaryLiteralValue] using is_zero_one_family.apply (h_binary hx) j
  | neg j =>
      rcases is_zero_one_family.apply (h_binary hx) j with hj | hj
      · right
        simp [binaryLiteralValue, hj]
      · left
        simp [binaryLiteralValue, hj]

/-- Adding the complemented-literal count turns the clique left-hand side into the sum of literal values. -/
private lemma cliqueInequalityLhs_addNegativeCount_eq_sumLiteralValue
    (C : Finset (BinaryLiteral B)) (x : B → ℝ) :
    cliqueInequalityLhs C x +
        Finset.sum C (fun l ↦ match l with | .var _ => (0 : ℝ) | .neg _ => 1) =
      Finset.sum C (binaryLiteralValue x) := by
  -- Merge the two sums so each literal can be normalized separately.
  rw [cliqueInequalityLhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l hl
  cases l with
  | var j =>
      simp [binaryLiteralValue]
  | neg j =>
      simp [binaryLiteralValue, sub_eq_add_neg, add_comm]

/-- On a feasible binary point, summing literal values counts active literals in a finite family. -/
private lemma sumLiteralValue_eq_cardFilterIsOne
    (feasible : Set (B → ℝ))
    (h_binary : ∀ ⦃x : B → ℝ⦄, x ∈ feasible → is_zero_one_family x)
    (C : Finset (BinaryLiteral B)) (x : B → ℝ)
    [DecidablePred (binaryLiteralIsOne x)] (hx : x ∈ feasible) :
    Finset.sum C (binaryLiteralValue x) =
      ((C.filter fun l ↦ binaryLiteralIsOne x l).card : ℝ) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
      simp
  | @insert l C hl ih =>
      -- Each new literal contributes either `0` or `1`, matching whether it survives the filter.
      rcases binaryLiteralValue_eq_zero_or_one_of_feasible feasible h_binary hx l with hzero | hone
      · have hnot : ¬ binaryLiteralIsOne x l := by
          simp [binaryLiteralIsOne, hzero]
        simp [Finset.filter_insert, hl, ih, hnot, hzero]
      · have hone' : binaryLiteralIsOne x l := by
          simp [binaryLiteralIsOne, hone]
        calc
          Finset.sum (insert l C) (binaryLiteralValue x)
              = binaryLiteralValue x l + Finset.sum C (binaryLiteralValue x) := by
                  simp [hl]
          _ = 1 + Finset.sum C (binaryLiteralValue x) := by rw [hone]
          _ = 1 + ((C.filter fun l ↦ binaryLiteralIsOne x l).card : ℝ) := by rw [ih]
          _ = ((insert l C).filter fun l ↦ binaryLiteralIsOne x l).card := by
                rw [Finset.filter_insert, ite_eq_left hone', Finset.card_insert_of_notMem]
                · rw [Nat.cast_add, Nat.cast_one]
                  linarith
                · simp [hl]

/-- A clique cannot contain two literals simultaneously active at the same feasible point. -/
private lemma activeLiteralFilterCard_le_one_of_clique
    (feasible : Set (B → ℝ))
    {C : Finset (BinaryLiteral B)}
    (hC : (conflictGraph feasible).IsClique C)
    (x : B → ℝ) [DecidablePred (binaryLiteralIsOne x)] (hx : x ∈ feasible) :
    (C.filter fun l ↦ binaryLiteralIsOne x l).card ≤ 1 := by
  classical
  refine Finset.card_le_one_iff.2 ?_
  intro a b ha hb
  by_contra hab
  have haC : a ∈ C := (Finset.mem_filter.mp ha).1
  have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
  have ha1 : binaryLiteralIsOne x a := (Finset.mem_filter.mp ha).2
  have hb1 : binaryLiteralIsOne x b := (Finset.mem_filter.mp hb).2
  -- Two active members of the clique would violate the conflict relation on feasible points.
  have hab_conflict : literalConflict feasible a b := by
    exact (conflictGraph_adj_iff feasible a b).1 (hC haC hbC hab)
  exact hab_conflict.2 hx ⟨ha1, hb1⟩

/-- A clique of a conflict graph yields a valid inequality at every feasible binary point. -/
theorem cliqueInequalityValid
    (feasible : Set (B → ℝ))
    (h_binary : ∀ ⦃x : B → ℝ⦄, x ∈ feasible → is_zero_one_family x)
    {C : Finset (BinaryLiteral B)}
    (hC : (conflictGraph feasible).IsClique C)
    (x : B → ℝ) (hx : x ∈ feasible) :
    cliqueInequalityLhs C x ≤ cliqueInequalityRhs C := by
  classical
  -- Rewrite the displayed inequality as a bound on the number of active literals in the clique.
  have hsum_le :
      cliqueInequalityLhs C x +
          Finset.sum C (fun l ↦ match l with | .var _ => (0 : ℝ) | .neg _ => 1) ≤ 1 := by
    rw [cliqueInequalityLhs_addNegativeCount_eq_sumLiteralValue,
      sumLiteralValue_eq_cardFilterIsOne feasible h_binary C x hx]
    exact_mod_cast activeLiteralFilterCard_le_one_of_clique feasible hC x hx
  -- Moving the complemented-literal count back to the right yields the clique inequality.
  simpa [cliqueInequalityRhs] using (le_sub_iff_add_le).2 hsum_le

/-- If a clique contains a variable and its complement, every other literal is zero on each feasible binary point. -/
theorem cliqueWithComplementForcesZero
    (feasible : Set (B → ℝ))
    (h_binary : ∀ ⦃x : B → ℝ⦄, x ∈ feasible → is_zero_one_family x)
    {C : Finset (BinaryLiteral B)}
    (hC : (conflictGraph feasible).IsClique C)
    {k : B}
    (hk_var : BinaryLiteral.var k ∈ C)
    (hk_neg : BinaryLiteral.neg k ∈ C)
    (l : BinaryLiteral B) (hl : l ∈ C)
    (hl_var : l ≠ BinaryLiteral.var k)
    (hl_neg : l ≠ BinaryLiteral.neg k)
    (x : B → ℝ) (hx : x ∈ feasible) :
    binaryLiteralValue x l = 0 := by
  -- One of `x_k` or `1 - x_k` is active, and its conflicts rule out `l` being active.
  rcases is_zero_one_family.apply (h_binary hx) k with hk0 | hk1
  · have hnot_active : ¬ binaryLiteralIsOne x l := by
      intro hl_one
      have hconflict : literalConflict feasible (BinaryLiteral.neg k) l := by
        exact (conflictGraph_adj_iff feasible (BinaryLiteral.neg k) l).1 <|
          hC hk_neg hl (fun hEq ↦ hl_neg hEq.symm)
      have hk_neg_one : binaryLiteralIsOne x (BinaryLiteral.neg k) := by
        simp [binaryLiteralIsOne, binaryLiteralValue, hk0]
      exact hconflict.2 hx ⟨hk_neg_one, hl_one⟩
    rcases binaryLiteralValue_eq_zero_or_one_of_feasible feasible h_binary hx l with hzero | hone
    · exact hzero
    · exact False.elim <| hnot_active <| by simpa [binaryLiteralIsOne] using hone
  · have hnot_active : ¬ binaryLiteralIsOne x l := by
      intro hl_one
      have hconflict : literalConflict feasible (BinaryLiteral.var k) l := by
        exact (conflictGraph_adj_iff feasible (BinaryLiteral.var k) l).1 <|
          hC hk_var hl (fun hEq ↦ hl_var hEq.symm)
      have hk_var_one : binaryLiteralIsOne x (BinaryLiteral.var k) := by
        simp [binaryLiteralIsOne, binaryLiteralValue, hk1]
      exact hconflict.2 hx ⟨hk_var_one, hl_one⟩
    rcases binaryLiteralValue_eq_zero_or_one_of_feasible feasible h_binary hx l with hzero | hone
    · exact hzero
    · exact False.elim <| hnot_active <| by simpa [binaryLiteralIsOne] using hone


end ReasLib.Optimization.IntegerProgramming
