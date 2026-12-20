/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Valid inequalities on convex hulls

A linear inequality is valid on a set if and only if it is valid on its real convex
hull. The result follows from convexity of the halfspace defined by the inequality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 7.4.3.
-/

open scoped Matrix

public section

/-- The dot-product inequality `a ⬝ᵥ x ≤ b` is valid on the real convex hull of `S`
if and only if it is valid on `S`. -/
theorem is_valid_inequality.convexHull_iff
    {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {a : ι → ℝ} {b : ℝ} :
    is_valid_inequality (convexHull ℝ S) a b ↔ is_valid_inequality S a b := by
  have hconv : Convex ℝ {x : ι → ℝ | a ⬝ᵥ x ≤ b} := by
    simpa only [dotProductBilin_apply_apply] using
      convex_halfSpace_le (dotProductBilin ℝ ℝ a).isLinear b
  rw [is_valid_inequality_iff, is_valid_inequality_iff]
  change convexHull ℝ S ⊆ {x | a ⬝ᵥ x ≤ b} ↔ S ⊆ {x | a ⬝ᵥ x ≤ b}
  exact hconv.convexHull_subset_iff
