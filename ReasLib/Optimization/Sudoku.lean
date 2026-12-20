/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ZeroOne
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Defs

/-!
# Sudoku feasible sets

A binary encoding of a nine-by-nine Sudoku grid selects one digit per cell
and requires each digit to appear once in each row, column, and three-by-three
block. The module also defines grid-valued constraints using injectivity
within rows, columns, and blocks. Both formulations require agreement with
the supplied clues.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.6.
-/

open scoped BigOperators

public section

open ReasLib.Optimization.IntegerProgramming

namespace Sudoku

/-- The coordinate of an entry inside a `3 × 3` block, with `Fin 3` block indices corresponding
to the textbook block starts `1, 4, 7` after shifting from one-based to zero-based indexing. -/
@[expose] def blockCoord (b q : Fin 3) : Fin 9 :=
  Fin.ofNat 9 (3 * (b : ℕ) + (q : ℕ))

/-- Expanding `blockCoord` gives the zero-based block-start-plus-offset formula. -/
theorem blockCoord_def (b q : Fin 3) :
    blockCoord b q = Fin.ofNat 9 (3 * (b : ℕ) + (q : ℕ)) :=
  rfl

/-- A candidate Sudoku completion respects the given clues when every specified digit is forced to
appear in its prescribed cell. -/
@[expose] def respectsClues (clues : Fin 9 → Fin 9 → Option (Fin 9))
    (x : Fin 9 → Fin 9 → Fin 9 → ℤ) : Prop :=
  ∀ i j, match clues i j with
    | none => True
    | some k => x i j k = 1

/-- Membership in `respectsClues clues x` is exactly the clue-fixing condition from the source
formulation. -/
theorem respectsClues_iff {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} :
    respectsClues clues x ↔
      ∀ i j, match clues i j with
        | none => True
        | some k => x i j k = 1 :=
  Iff.rfl

/-- The Sudoku feasible region attached to a partial clue assignment consists of the integer
families satisfying the binary, row, column, block, cell, and clue-fixing constraints. -/
@[expose] def feasibleSet (clues : Fin 9 → Fin 9 → Option (Fin 9)) :
    Set (Fin 9 → Fin 9 → Fin 9 → ℤ) :=
  {x |
    is_zero_one_family (fun ijk : Fin 9 × Fin 9 × Fin 9 ↦ x ijk.1 ijk.2.1 ijk.2.2) ∧
      (∀ j k, (∑ i : Fin 9, x i j k) = 1) ∧
      (∀ i k, (∑ j : Fin 9, x i j k) = 1) ∧
      (∀ bi bj k, (∑ q : Fin 3, ∑ r : Fin 3, x (blockCoord bi q) (blockCoord bj r) k) = 1) ∧
      (∀ i j, (∑ k : Fin 9, x i j k) = 1) ∧
      respectsClues clues x}

/-- Membership in `feasibleSet clues` means that `x` satisfies the binary, column, row, block,
cell, and clue conditions. -/
theorem mem_feasibleSet_iff {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} :
    x ∈ feasibleSet clues ↔
      (∀ i j k, x i j k = 0 ∨ x i j k = 1) ∧
      (∀ j k, (∑ i : Fin 9, x i j k) = 1) ∧
      (∀ i k, (∑ j : Fin 9, x i j k) = 1) ∧
      (∀ bi bj k, (∑ q : Fin 3, ∑ r : Fin 3, x (blockCoord bi q) (blockCoord bj r) k) = 1) ∧
      (∀ i j, (∑ k : Fin 9, x i j k) = 1) ∧
      (∀ i j, match clues i j with
        | none => True
        | some k => x i j k = 1) := by
  simp [feasibleSet, respectsClues, is_zero_one_family_iff]

/-- Every variable in a feasible Sudoku completion model is binary. -/
theorem feasible_binary {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) (i j k : Fin 9) :
    x i j k = 0 ∨ x i j k = 1 :=
  (mem_feasibleSet_iff.mp hx).1 i j k

/-- In a feasible Sudoku completion model, each digit `k` appears exactly once in every column
`j`. -/
theorem feasible_columnDigitSum_eq_one {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) (j k : Fin 9) :
    (∑ i : Fin 9, x i j k) = 1 :=
  (mem_feasibleSet_iff.mp hx).2.1 j k

/-- In a feasible Sudoku completion model, each digit `k` appears exactly once in every row
`i`. -/
theorem feasible_rowDigitSum_eq_one {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) (i k : Fin 9) :
    (∑ j : Fin 9, x i j k) = 1 :=
  (mem_feasibleSet_iff.mp hx).2.2.1 i k

/-- In a feasible Sudoku completion model, each digit `k` appears exactly once in every
`3 × 3` block indexed by `(bi, bj)`. -/
theorem feasible_blockDigitSum_eq_one {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) (bi bj : Fin 3) (k : Fin 9) :
    (∑ q : Fin 3, ∑ r : Fin 3, x (blockCoord bi q) (blockCoord bj r) k) = 1 :=
  (mem_feasibleSet_iff.mp hx).2.2.2.1 bi bj k

/-- In a feasible Sudoku completion model, each cell `(i, j)` receives exactly one digit. -/
theorem feasible_cellSum_eq_one {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) (i j : Fin 9) :
    (∑ k : Fin 9, x i j k) = 1 :=
  (mem_feasibleSet_iff.mp hx).2.2.2.2.1 i j

/-- A feasible Sudoku completion model satisfies the clue-fixing constraints. -/
theorem feasible_respectsClues {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues) :
    respectsClues clues x := by
  simpa [respectsClues] using (mem_feasibleSet_iff.mp hx).2.2.2.2.2

/-- A fixed clue in a feasible Sudoku completion model forces the corresponding binary variable to
`1`. -/
theorem feasible_clue {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9 → ℤ} (hx : x ∈ feasibleSet clues)
    {i j : Fin 9} {k : Fin 9} (h_clue : clues i j = some k) :
    x i j k = 1 := by
  simpa [h_clue] using feasible_respectsClues hx i j

/-- The entries of the `3 × 3` block with zero-based anchor indices `(bi, bj)` in a candidate grid. -/
@[expose] def block (x : Fin 9 → Fin 9 → Fin 9) (bi bj : Fin 3) : Fin 3 × Fin 3 → Fin 9 :=
  fun qr ↦ x (blockCoord bi qr.1) (blockCoord bj qr.2)

/-- Unfolding equation for the block view. -/
@[simp] theorem block_apply (x : Fin 9 → Fin 9 → Fin 9) (bi bj q r : Fin 3) :
    block x bi bj (q, r) = x (blockCoord bi q) (blockCoord bj r) :=
  rfl

/-- A candidate Sudoku completion respects every specified clue. -/
def respectsGivens (clues : Fin 9 → Fin 9 → Option (Fin 9))
    (x : Fin 9 → Fin 9 → Fin 9) : Prop :=
  ∀ i j, match clues i j with
    | none => True
    | some k => x i j = k

/-- Unfolding characterization of clue agreement. -/
@[simp] theorem respectsGivens_iff {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} :
    respectsGivens clues x ↔
      ∀ i j, match clues i j with
        | none => True
        | some k => x i j = k :=
  Iff.rfl

/-- The row, column, block, and clue constraints for a finite Sudoku grid. -/
def constraints (clues : Fin 9 → Fin 9 → Option (Fin 9))
    (x : Fin 9 → Fin 9 → Fin 9) : Prop :=
  (∀ i, Function.Injective (x i)) ∧
    (∀ j, Function.Injective (fun i ↦ x i j)) ∧
    (∀ bi bj, Function.Injective (block x bi bj)) ∧
    respectsGivens clues x

/-- Unfolding characterization of the Sudoku constraints. -/
@[simp] theorem constraints_iff {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} :
    constraints clues x ↔
      (∀ i, Function.Injective (x i)) ∧
        (∀ j, Function.Injective (fun i ↦ x i j)) ∧
        (∀ bi bj, Function.Injective (block x bi bj)) ∧
        respectsGivens clues x :=
  Iff.rfl

/-- The set of grids satisfying the Sudoku constraints for a clue table. -/
def constraintSet (clues : Fin 9 → Fin 9 → Option (Fin 9)) :
    Set (Fin 9 → Fin 9 → Fin 9) :=
  {x | constraints clues x}

/-- Membership in the Sudoku constraint set exposes all four component conditions. -/
@[simp] theorem mem_constraintSet_iff {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} :
    x ∈ constraintSet clues ↔
      (∀ i, Function.Injective (x i)) ∧
        (∀ j, Function.Injective (fun i ↦ x i j)) ∧
        (∀ bi bj, Function.Injective (block x bi bj)) ∧
        respectsGivens clues x :=
  Iff.rfl

/-- The row injectivity component of the Sudoku constraints. -/
theorem constraints_rowInjective {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} (h_constraints : constraints clues x) (i : Fin 9) :
    Function.Injective (x i) :=
  h_constraints.1 i

/-- The column injectivity component of the Sudoku constraints. -/
theorem constraints_colInjective {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} (h_constraints : constraints clues x) (j : Fin 9) :
    Function.Injective (fun i ↦ x i j) :=
  h_constraints.2.1 j

/-- The block injectivity component of the Sudoku constraints. -/
theorem constraints_blockInjective {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} (h_constraints : constraints clues x) (bi bj : Fin 3) :
    Function.Injective (block x bi bj) :=
  h_constraints.2.2.1 bi bj

/-- The clue-agreement component of the Sudoku constraints. -/
theorem constraints_respectsGivens {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} (h_constraints : constraints clues x) :
    respectsGivens clues x :=
  h_constraints.2.2.2

/-- A matching clue fixes the corresponding cell value. -/
theorem constraints_clue {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {x : Fin 9 → Fin 9 → Fin 9} (h_constraints : constraints clues x)
    {i j : Fin 9} {k : Fin 9} (h_clue : clues i j = some k) :
    x i j = k := by
  simpa [h_clue] using constraints_respectsGivens h_constraints i j

end Sudoku

end
