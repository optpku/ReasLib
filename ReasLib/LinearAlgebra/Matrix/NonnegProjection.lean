/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Set.Defs

/-! # Projection onto entrywise nonnegative matrices -/

public section

universe u v

namespace Matrix

variable {row : Type u} {col : Type v}

/-- Project a real matrix onto the entrywise nonnegative cone by clamping each entry to zero
if it is negative. -/
@[expose] noncomputable def projNonneg (U : Matrix row col ℝ) : Matrix row col ℝ :=
  U.map (max (0 : ℝ))

/-- An entry of the projected matrix is the maximum of zero and the corresponding input entry. -/
lemma projNonneg_apply (U : Matrix row col ℝ) (i : row) (j : col) :
    U.projNonneg i j = max 0 (U i j) := by
  -- Evaluating the matrix map applies the clamp to this entry.
  simp only [projNonneg, Matrix.map_apply]

/-- The projected matrix belongs to the cone of entrywise nonnegative matrices. -/
lemma projNonneg_mem (U : Matrix row col ℝ) :
    U.projNonneg ∈ (Set.Ici (0 : ℝ)).matrix := by
  -- Check the cone constraint entrywise using the lower bound on the maximum.
  refine Set.mem_matrix.mpr fun i j ↦ Set.mem_Ici.mpr ?_
  rw [projNonneg_apply]
  exact le_max_left 0 (U i j)

end Matrix
