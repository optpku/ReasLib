/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge weights from real matrices

`Matrix.toSym2Weight` assigns a weight to an unordered pair of vertices by
averaging the two orientations of the corresponding matrix entry. This
recovers the original entries for symmetric matrices and gives nonnegative
weights whenever all entries are nonnegative. On a complete simple graph
the construction uses the off-diagonal entries as edge weights.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.2.
-/

public section

namespace Matrix

variable {n : ℕ}

/-- Convert a complete-graph weight matrix into the repository's canonical `Sym2`-indexed edge
weight on unordered vertex pairs by symmetrizing the matrix entries. On symmetric matrices, this
recovers the original off-diagonal weights, while diagonal terms are harmless because the complete
graph edge set contains no loops. -/
@[expose] noncomputable def toSym2Weight (w : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j ↦ (w i j + w j i) / 2, by
    intro i j
    ring⟩

/-- On the unordered pair `s(i, j)`, `toSym2Weight w` is the average of the two matrix
orientations. -/
@[simp] theorem toSym2Weight_apply
    (w : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    toSym2Weight w s(i, j) = (w i j + w j i) / 2 := rfl

/-- For a symmetric weight matrix, `toSym2Weight` agrees with the original matrix entries. -/
theorem toSym2Weight_apply_of_isSymm
    (w : Matrix (Fin n) (Fin n) ℝ) (h_symm : w.IsSymm) (i j : Fin n) :
    toSym2Weight w s(i, j) = w i j := by
  rw [toSym2Weight_apply]
  have hij : w j i = w i j := h_symm.apply i j
  rw [hij]
  ring

/-- For a symmetric nonnegative weight matrix, the induced `Sym2`-indexed edge weight is
entrywise nonnegative. -/
theorem toSym2Weight_nonneg_of_isSymm
    (w : Matrix (Fin n) (Fin n) ℝ) (h_symm : w.IsSymm)
    (h_nonneg : ∀ i j, 0 ≤ w i j) (e : Sym2 (Fin n)) :
    0 ≤ toSym2Weight w e := by
  refine Sym2.ind ?_ e
  intro i j
  rw [toSym2Weight_apply_of_isSymm w h_symm i j]
  exact h_nonneg i j

/-- Entrywise nonnegativity of the matrix entries transfers to the canonical `Sym2`-indexed weight
function. -/
theorem toSym2Weight_nonneg
    (w : Matrix (Fin n) (Fin n) ℝ) (h_nonneg : ∀ i j, 0 ≤ w i j) (e : Sym2 (Fin n)) :
    0 ≤ toSym2Weight w e := by
  refine Sym2.ind ?_ e
  intro i j
  rw [toSym2Weight_apply]
  exact div_nonneg (add_nonneg (h_nonneg i j) (h_nonneg j i)) (by norm_num)


end Matrix
