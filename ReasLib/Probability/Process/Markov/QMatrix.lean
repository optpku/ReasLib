/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Q-matrices

A Q-matrix has nonnegative off-diagonal jump rates and each row converges
unconditionally to zero. The diagonal entry is therefore the negative
of the total rate of jumping to other states. The module gives the
vanishing row sums in terms of `tsum` and verifies that the zero matrix
is a Q-matrix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open scoped BigOperators

universe u

namespace ProbabilityTheory

variable {E : Type u}

/-- A real-valued matrix `q` on a state space `E` is a Q-matrix if its off-diagonal
entries are nonnegative and each row has unconditional sum zero. Its diagonal entries
are consequently nonpositive. When a continuous-time Markov transition semigroup has
these rates, `q` is its infinitesimal generator matrix. -/
class IsQMatrix (q : E → E → ℝ) : Prop where
  /-- The off-diagonal entries of a Q-matrix are nonnegative jump rates. -/
  offDiag_nonneg : ∀ ⦃x y : E⦄, x ≠ y → 0 ≤ q x y
  /-- Every row of a Q-matrix has total sum `0`. -/
  row_hasSum_zero : ∀ x : E, HasSum (q x) 0

-- Subtract the diagonal singleton series from the row sum. The remaining off-diagonal
-- series has nonnegative terms, so its sum `-q x x` is nonnegative.
/-- The diagonal entries of a Q-matrix are nonpositive. -/
theorem IsQMatrix.diag_nonpos {q : E → E → ℝ} (hq : IsQMatrix q) (x : E) : q x x ≤ 0 := by
  classical
  have hOffDiagHasSum : HasSum (fun y : E ↦ if y = x then 0 else q x y) (-q x x) := by
    have hTerms :
        (fun y : E ↦ q x y - (if y = x then q x x else 0)) =
          (fun y : E ↦ if y = x then 0 else q x y) := by
      funext y
      by_cases hy : y = x <;> simp [hy]
    rw [← hTerms, ← zero_sub]
    exact (hq.row_hasSum_zero x).sub (hasSum_ite_eq x (q x x))
  have hOffDiagNonneg : 0 ≤ ∑' y : E, if y = x then 0 else q x y := by
    refine tsum_nonneg fun y ↦ ?_
    by_cases hy : y = x
    · rw [ite_eq_left hy]
    · simpa only [ite_eq_right hy] using hq.offDiag_nonneg (Ne.symm hy)
  rw [hOffDiagHasSum.tsum_eq] at hOffDiagNonneg
  exact neg_nonneg.mp hOffDiagNonneg

/-- Every row of a Q-matrix has `tsum` equal to `0`, by its unconditional convergence to `0`. -/
theorem IsQMatrix.row_tsum_eq_zero {q : E → E → ℝ} (hq : IsQMatrix q) (x : E) :
    ∑' y : E, q x y = 0 :=
  (hq.row_hasSum_zero x).tsum_eq

/-- The zero matrix is a Q-matrix: its off-diagonal entries are nonnegative and
each row is the constant-zero series, whose sum is zero. -/
instance instIsQMatrixZero : IsQMatrix (fun _ _ : E ↦ 0) where
  offDiag_nonneg := by
    intro _ _ _
    exact le_rfl
  row_hasSum_zero := fun _ ↦ hasSum_zero

end ProbabilityTheory
