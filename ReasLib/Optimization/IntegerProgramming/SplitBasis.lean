/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Row supports for split normals

A multiplier supported on a row set `B` represents a split normal `π` when its
linear combination of the matrix rows equals `π` and its entries vanish off `B`.
The split-basis family consists of the row sets that admit a unique such
multiplier. The module also defines the family of linearly independent row sets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.1.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n : ℕ}

/-- A row multiplier supported on `B` whose left multiplication with `A` reproduces the split
vector `π`. -/
@[expose] def IsSupportedSplitRowMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : Fin n → ℤ)
    (B : Finset (Fin m))
    (u : Fin m → ℝ) : Prop :=
  (u ᵥ* A = fun j : Fin n ↦ (π j : ℝ)) ∧
    ∀ i : Fin m, i ∉ B → u i = 0

/-- A supported split row multiplier reproduces `π` and vanishes off `B`. -/
theorem isSupportedSplitRowMultiplier_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : Fin n → ℤ)
    (B : Finset (Fin m))
    (u : Fin m → ℝ) :
    IsSupportedSplitRowMultiplier A π B u ↔
      (u ᵥ* A = fun j : Fin n ↦ (π j : ℝ)) ∧
        ∀ i : Fin m, i ∉ B → u i = 0 :=
  Iff.rfl

/-- The family of row sets `B` for which the split vector `π` admits a unique supported row
multiplier. -/
@[expose] def splitBasisFamily
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : Fin n → ℤ) : Set (Finset (Fin m)) :=
  {B : Finset (Fin m) | ∃! u : Fin m → ℝ, IsSupportedSplitRowMultiplier A π B u}

/-- A row set `B` belongs to the split-basis family exactly when `π` admits a unique row
multiplier supported on `B`. -/
theorem mem_splitBasisFamily_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : Fin n → ℤ)
    (B : Finset (Fin m)) :
    B ∈ splitBasisFamily A π ↔ ∃! u : Fin m → ℝ, IsSupportedSplitRowMultiplier A π B u :=
  Iff.rfl

/-- The finite row sets of `A` whose indexed rows are linearly independent over `ℝ`. These
sets can serve as independent row supports in split-cut reductions. -/
@[expose] def independentRowSets
    (A : Matrix (Fin m) (Fin n) ℝ) : Set (Finset (Fin m)) :=
  {B : Finset (Fin m) |
    LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ A i.1)}

/-- A row set `B` belongs to the independent-row family of `A` exactly when the rows
indexed by the membership subtype of `B` are linearly independent. -/
theorem mem_independentRowSets_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin m)) :
    B ∈ independentRowSets A ↔
      LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ A i.1) :=
  Iff.rfl

end Matrix
