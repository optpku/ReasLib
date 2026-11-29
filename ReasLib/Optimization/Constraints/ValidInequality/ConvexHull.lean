module

public import ReasLib.Optimization.Constraints.ValidInequality
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.ToLin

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
