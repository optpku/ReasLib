/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Permutation
public import ReasLib.Order.Rearrangement
public import ReasLib.Analysis.FunctionSymmetry.SymmetricFunction

/-!
# Permutation-symmetric functions

A proper extended-real-valued function of finitely many real coordinates
is permutation symmetric when every coordinate permutation leaves its
value unchanged. Sorting the coordinates in decreasing order gives a
representative of each orbit. The module characterizes symmetry by
equality of the function's values at each vector and its decreasing
rearrangement.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

variable {n : ℕ}

/-- A proper extended-real-valued function on `ℝ^n` is permutation symmetric when it is invariant
under every coordinate-permutation orthogonal matrix. -/
abbrev IsPermutationSymmetricFunction (f : (Fin n → ℝ) → EReal) : Prop :=
  IsSymmetricFunction (permutationOrthogonalFamily n) f

/-- Decreasing rearrangement is obtained by applying the sorting-and-reversal permutation matrix. -/
lemma descendingRearrangement_eq_sort_perm_smul
    (x : Fin n → ℝ) :
    permutationOrthogonalMatrix (Tuple.sort x * Fin.revPerm) • x = descendingRearrangement x := by
  -- The source proof picks the sorted orbit representative by applying the sorting permutation.
  rw [permutationOrthogonalMatrix_smul]
  simp [descendingRearrangement, Equiv.Perm.coe_mul]

/-- A permutation symmetric function is exactly a proper function whose value depends only on the
decreasing rearrangement `descendingRearrangement x`. -/
theorem isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement
    (f : (Fin n → ℝ) → EReal) :
    IsPermutationSymmetricFunction f ↔
      IsProperExtendedRealFunction f ∧ ∀ x, f x = f (descendingRearrangement x) := by
  constructor
  · intro hf
    refine ⟨hf.toIsProperExtendedRealFunction, ?_⟩
    intro x
    -- The forward direction evaluates `f` on the canonical representative `descendingRearrangement x` of the orbit of
    -- `x`, obtained by the concrete sorting permutation.
    have hsort :=
      hf.map_smul
        (permutationOrthogonalMatrix (Tuple.sort x * Fin.revPerm))
        (by exact Set.mem_range_self (Tuple.sort x * Fin.revPerm))
        x
    simpa [descendingRearrangement_eq_sort_perm_smul x] using hsort.symm
  · rintro ⟨hproper, hdesc⟩
    refine
      { toIsProperExtendedRealFunction := hproper
        map_smul := ?_ }
    intro A hA x
    -- The reverse direction reduces an arbitrary orbit point `A • x` to the same decreasing
    -- rearrangement `descendingRearrangement x`, so `f` is constant on the whole permutation orbit.
    rcases hA with ⟨σ, rfl⟩
    calc
      f (permutationOrthogonalMatrix σ • x)
          = f (descendingRearrangement (permutationOrthogonalMatrix σ • x)) := hdesc _
      _ = f (descendingRearrangement x) := by
        rw [permutationOrthogonalMatrix_smul, descendingRearrangement_comp_perm]
      _ = f x := (hdesc x).symm
