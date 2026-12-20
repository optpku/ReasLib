/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.InnerProductSpace.Cocoercive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic first differences in three dimensions

The cyclic difference operator `B` sends `(x₁, x₂, x₃)` to
`(x₁ - x₂, x₂ - x₃, x₃ - x₁)`. The identity `‖B x‖² = 2 ⟪B x, x⟫`
gives `1 / 2`-cocoercivity. Expressing the same squared norm as
`3 ‖x‖² - (∑ i, x i)²` gives a Lipschitz constant of `√3`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 4.
-/

public section

open scoped Matrix

noncomputable section

/-- The matrix whose rows are the cyclic first-difference coefficients on `ℝ^3`. -/
@[expose] def Matrix.cyclicDifferenceThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0; 0, 1, -1; -1, 0, 1]

namespace EuclideanSpace

/-- The linear operator on `ℝ^3` defined by the matrix of cyclic first differences. -/
@[expose] def cyclicDifferenceThree :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.cyclicDifferenceThree.toEuclideanLin

/-- The cyclic difference operator sends `(ξ₁, ξ₂, ξ₃)` to
`(ξ₁ - ξ₂, ξ₂ - ξ₃, ξ₃ - ξ₁)`. -/
-- Proof sketch: expand `cyclicDifferenceThree`, evaluate the matrix-vector product row by
-- row, and transport back along `EuclideanSpace.equiv`.
theorem cyclicDifferenceThree_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cyclicDifferenceThree x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0 - x 1, x 1 - x 2, x 2 - x 0] := by
  -- Compute the three coordinates of the matrix-vector product explicitly.
  rw [cyclicDifferenceThree, Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;>
    simp [Matrix.cyclicDifferenceThree, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg, add_comm]

/-- The squared norm of `Bx` equals twice the inner product `⟪Bx, x⟫` for the cyclic difference
operator `B`. -/
-- Proof sketch: use `cyclicDifferenceThree_apply`, expand both sides in coordinates, and
-- simplify the quadratic expressions.
theorem cyclicDifferenceThree_norm_sq_eq_two_inner (x : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclicDifferenceThree x‖ ^ (2 : ℕ) =
      2 * inner ℝ (cyclicDifferenceThree x) x := by
  -- Rewrite `Bx` in coordinates and compare the two quadratic polynomials.
  rw [cyclicDifferenceThree_apply]
  rw [show inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![x 0 - x 1, x 1 - x 2, x 2 - x 0]) x =
      x 0 * (x 0 - x 1) + x 1 * (x 1 - x 2) + x 2 * (x 2 - x 0) by
      simpa [dotProduct, Fin.sum_univ_three] using
        (EuclideanSpace.inner_eq_star_dotProduct
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0 - x 1, x 1 - x 2, x 2 - x 0]) x)]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring_nf

/-- The squared norm of `Bx` is `3 ‖x‖²` minus the square of the coordinate sum for the cyclic
difference operator `B`. -/
-- Proof sketch: use `cyclicDifferenceThree_apply`, expand the coordinate formulas for
-- `‖Bx‖²`, `‖x‖²`, and `(∑ i, x i)^2`, and compare the resulting polynomials.
theorem cyclicDifferenceThree_norm_sq_eq_three_norm_sq_sub_sum_sq
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclicDifferenceThree x‖ ^ (2 : ℕ) =
      3 * ‖x‖ ^ (2 : ℕ) - (∑ i : Fin 3, x i) ^ (2 : ℕ) := by
  -- Expand both sides to the same coordinate polynomial and finish algebraically.
  rw [cyclicDifferenceThree_apply]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring_nf

/-- The cyclic difference operator has norm at most `√3` times the
norm of its argument. -/
-- Square the desired estimate, use the quadratic identity, and drop the nonnegative square term.
private lemma cyclicDifferenceThree_norm_le_sqrt_three (z : EuclideanSpace ℝ (Fin 3)) :
    ‖cyclicDifferenceThree z‖ ≤ (NNReal.sqrt 3 : ℝ) * ‖z‖ := by
  have hsquare : ‖cyclicDifferenceThree z‖ ^ (2 : ℕ) ≤
      ((NNReal.sqrt 3 : ℝ) * ‖z‖) ^ (2 : ℕ) := by
    have hsqrt : ((NNReal.sqrt 3 : ℝ) ^ (2 : ℕ)) = 3 := by
      rw [Real.coe_sqrt, Real.sq_sqrt (by positivity)]
      norm_num
    calc
      ‖cyclicDifferenceThree z‖ ^ (2 : ℕ)
          = 3 * ‖z‖ ^ (2 : ℕ) - (∑ i : Fin 3, z i) ^ (2 : ℕ) :=
            cyclicDifferenceThree_norm_sq_eq_three_norm_sq_sub_sum_sq z
      _ ≤ 3 * ‖z‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (∑ i : Fin 3, z i)]
      _ = ((NNReal.sqrt 3 : ℝ) * ‖z‖) ^ (2 : ℕ) := by
        rw [mul_pow, hsqrt]
  exact le_of_sq_le_sq hsquare (by positivity)

/-- The cyclic difference operator is `1 / 2`-cocoercive on `ℝ^3`. -/
theorem cyclicDifferenceThree_cocoerciveOn :
    CocoerciveOn (1 / 2 : ℝ) Set.univ (fun x : Set.univ ↦ cyclicDifferenceThree x) := by
  refine ⟨by norm_num, ?_⟩
  intro x y
  change (1 / 2 : ℝ) * ‖cyclicDifferenceThree x - cyclicDifferenceThree y‖ ^ (2 : ℕ) ≤
    inner ℝ ((x : EuclideanSpace ℝ (Fin 3)) - y)
      (cyclicDifferenceThree x - cyclicDifferenceThree y)
  rw [← cyclicDifferenceThree.map_sub]
  have h_identity := cyclicDifferenceThree_norm_sq_eq_two_inner ((x : EuclideanSpace ℝ (Fin 3)) - y)
  have h_eq :
      (1 / 2 : ℝ) * ‖cyclicDifferenceThree ((x : EuclideanSpace ℝ (Fin 3)) - y)‖ ^ (2 : ℕ) =
        inner ℝ (cyclicDifferenceThree ((x : EuclideanSpace ℝ (Fin 3)) - y)) ((x : EuclideanSpace ℝ (Fin 3)) - y) := by
    nlinarith [h_identity]
  rw [real_inner_comm _ ((x : EuclideanSpace ℝ (Fin 3)) - y)]
  exact h_eq.le

/-- The cyclic difference operator is `√3`-Lipschitz on `ℝ^3`. -/
theorem cyclicDifferenceThree_lipschitzWith :
    LipschitzWith (NNReal.sqrt 3) cyclicDifferenceThree := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← cyclicDifferenceThree.map_sub]
  exact cyclicDifferenceThree_norm_le_sqrt_three (x - y)

/-- The cyclic difference operator associated to
`B = [[1, -1, 0], [0, 1, -1], [-1, 0, 1]]` is `1 / 2`-cocoercive on `ℝ^3` and is
`√3`-Lipschitz continuous. -/
-- Proof sketch: apply
-- `cyclicDifferenceThree_norm_sq_eq_two_inner` and
-- `cyclicDifferenceThree_norm_sq_eq_three_norm_sq_sub_sum_sq` to `x - y`; the first identity
-- gives the `1 / 2`-cocoercivity inequality, and the second gives the `√3` Lipschitz bound from
-- the nonnegativity of `(∑ i, (x - y) i)^2`.
theorem cyclicDifferenceThree_cocoercive_and_lipschitz :
    CocoerciveOn (1 / 2 : ℝ) Set.univ (fun x : Set.univ ↦ cyclicDifferenceThree x) ∧
    LipschitzWith (NNReal.sqrt 3) cyclicDifferenceThree := by
  exact ⟨cyclicDifferenceThree_cocoerciveOn, cyclicDifferenceThree_lipschitzWith⟩

end EuclideanSpace
