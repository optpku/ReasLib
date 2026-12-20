/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import ReasLib.Optimization.Farkas

/-!
# Slack bounds for nonnegative equality fibers

If `a ≥ 0` and `a ⬝ᵥ s ≥ 1` on the fiber `s ≥ 0`, `A *ᵥ s = b`, there is a
constant `K ≥ 0` such that `1 - a ⬝ᵥ s` is at most `K` times the sum of the
absolute equality residuals for every `s ≥ 0`. The proof uses a row multiplier
when the fiber is nonempty and a Farkas certificate when it is empty.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 6.2.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

variable {p k : ℕ}

/-- The absolute dot product is bounded by the product of the coordinatewise `L1` sums. -/
private lemma dotProduct_le_sumAbs_mul_sumAbs
    (v r : Fin p → ℝ) :
    |v ⬝ᵥ r| ≤ (∑ i : Fin p, |v i|) * ∑ i : Fin p, |r i| := by
  calc
    |v ⬝ᵥ r| ≤ ∑ i : Fin p, |v i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin p, |v i| * |r i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin p, (∑ j : Fin p, |v j|) * |r i| := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
        (abs_nonneg (r i))
    _ = (∑ i : Fin p, |v i|) * ∑ i : Fin p, |r i| := by
      rw [Finset.mul_sum]

/-- If `a` is nonnegative and `1 ≤ a ⬝ᵥ s` is valid on the nonnegative equality fiber
`A *ᵥ s = b`, then a nonnegative constant bounds `1 - a ⬝ᵥ s` by a multiple of the `L1`
equality residual for every nonnegative `s`. The fiber may be empty. -/
lemma exists_nonnegative_fiber_slack_bound
    (A : Matrix (Fin p) (Fin k) ℝ)
    (b : Fin p → ℝ)
    (a : Fin k → ℝ)
    (ha_nonneg : 0 ≤ a)
    (hvalid :
      ∀ s : Fin k → ℝ, 0 ≤ s → A *ᵥ s = b → 1 ≤ a ⬝ᵥ s) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : Fin k → ℝ, 0 ≤ s →
        1 - a ⬝ᵥ s ≤ K * ∑ i : Fin p, |(A *ᵥ s - b) i| := by
  classical
  by_cases hfiber : ∃ s : Fin k → ℝ, A *ᵥ s = b ∧ 0 ≤ s
  · rcases hfiber with ⟨s₀, hs₀eq, hs₀nonneg⟩
    let N : Matrix (Fin k) (Fin k) ℝ := -(1 : Matrix (Fin k) (Fin k) ℝ)
    have hP_nonempty :
        (_root_.mixed_constraint_polyhedron N 0 A b).Nonempty := by
      refine ⟨s₀, ?_⟩
      rw [_root_.mem_mixed_constraint_polyhedron]
      constructor
      · simpa [N, Matrix.neg_mulVec, Matrix.one_mulVec] using
          (neg_nonpos.mpr hs₀nonneg)
      · exact hs₀eq
    have hvalid_upper :
        _root_.is_valid_inequality (_root_.mixed_constraint_polyhedron N 0 A b) (-a) (-1) := by
      rw [_root_.is_valid_inequality_iff]
      intro s hs
      rw [_root_.mem_mixed_constraint_polyhedron] at hs
      have hs_nonneg : 0 ≤ s := by
        have hs_neg : -s ≤ 0 := by
          simpa [N, Matrix.neg_mulVec, Matrix.one_mulVec] using hs.1
        exact neg_nonpos.mp hs_neg
      have has := hvalid s hs_nonneg hs.2
      simpa [neg_dotProduct] using (neg_le_neg has)
    obtain ⟨u, v, hu_nonneg, hrow, hrhs⟩ :=
      (_root_.valid_inequality_iff_exists_mixed_row_multiplier
        N 0 A b (-a) (-1) hP_nonempty).mp hvalid_upper
    refine ⟨∑ i : Fin p, |v i|, Finset.sum_nonneg (fun i _ ↦ abs_nonneg (v i)), ?_⟩
    intro s hs_nonneg
    have hu_term_nonpos : u ⬝ᵥ (N *ᵥ s) ≤ 0 := by
      have hNmul : N *ᵥ s = -s := by
        simp [N, Matrix.neg_mulVec, Matrix.one_mulVec]
      rw [hNmul, dotProduct_neg]
      exact neg_nonpos.mpr (dotProduct_nonneg_of_nonneg hu_nonneg hs_nonneg)
    have hrow_eval :
        (-a) ⬝ᵥ s = u ⬝ᵥ (N *ᵥ s) + v ⬝ᵥ (A *ᵥ s) := by
      calc
        (-a) ⬝ᵥ s = (u ᵥ* N + v ᵥ* A) ⬝ᵥ s := by rw [hrow]
        _ = (u ᵥ* N) ⬝ᵥ s + (v ᵥ* A) ⬝ᵥ s := add_dotProduct _ _ _
        _ = u ⬝ᵥ (N *ᵥ s) + v ⬝ᵥ (A *ᵥ s) := by
          rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hrhs' : v ⬝ᵥ b ≤ -1 := by simpa using hrhs
    have hslack_le : 1 - a ⬝ᵥ s ≤ v ⬝ᵥ (A *ᵥ s - b) := by
      rw [dotProduct_sub]
      rw [neg_dotProduct] at hrow_eval
      linarith
    exact hslack_le.trans <|
      (le_abs_self _).trans (dotProduct_le_sumAbs_mul_sumAbs v (A *ᵥ s - b))
  · have hnot_dual :
        ¬ ∀ v : Fin p → ℝ, v ᵥ* A ≤ 0 → v ⬝ᵥ b ≤ 0 := by
      intro hdual
      exact hfiber
        ((_root_.feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers A b).mpr hdual)
    push Not at hnot_dual
    rcases hnot_dual with ⟨v, hvrow, hvb_pos⟩
    let K : ℝ := (v ⬝ᵥ b)⁻¹ * ∑ i : Fin p, |v i|
    have hK_nonneg : 0 ≤ K :=
      mul_nonneg (inv_nonneg.mpr hvb_pos.le) (Finset.sum_nonneg (fun i _ ↦ abs_nonneg (v i)))
    refine ⟨K, hK_nonneg, ?_⟩
    intro s hs_nonneg
    have hvAs_nonpos : v ⬝ᵥ (A *ᵥ s) ≤ 0 := by
      calc
        v ⬝ᵥ (A *ᵥ s) = (v ᵥ* A) ⬝ᵥ s := Matrix.dotProduct_mulVec _ _ _
        _ ≤ 0 ⬝ᵥ s := dotProduct_le_dotProduct_of_nonneg_right hvrow hs_nonneg
        _ = 0 := zero_dotProduct s
    have hvb_le_abs : v ⬝ᵥ b ≤ |v ⬝ᵥ (A *ᵥ s - b)| := by
      rw [dotProduct_sub]
      have hneg : v ⬝ᵥ (A *ᵥ s) - v ⬝ᵥ b < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    have hvb_le_product :
        v ⬝ᵥ b ≤ (∑ i : Fin p, |v i|) * ∑ i : Fin p, |(A *ᵥ s - b) i| :=
      hvb_le_abs.trans (dotProduct_le_sumAbs_mul_sumAbs v (A *ᵥ s - b))
    have hone_le_product :
        1 ≤ K * ∑ i : Fin p, |(A *ᵥ s - b) i| := by
      have hscaled := mul_le_mul_of_nonneg_left hvb_le_product (inv_nonneg.mpr hvb_pos.le)
      simpa [K, hvb_pos.ne', mul_assoc] using hscaled
    have hadot_nonneg : 0 ≤ a ⬝ᵥ s :=
      dotProduct_nonneg_of_nonneg ha_nonneg hs_nonneg
    exact (sub_le_self 1 hadot_nonneg).trans hone_le_product

end Matrix
