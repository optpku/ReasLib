/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner products and squared distances of weighted sums

For common real weights summing to one, the weighted sum of diagonal inner
products equals the inner product of the two affine combinations plus a
weighted sum of pairwise difference inner products. Specializing to a single
family gives the squared-norm identity. Translating the family shows that
the weighted sum of squared distances to any center equals the sum about
the weighted barycenter plus the squared distance from that barycenter
to the center.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 9.
-/

namespace InnerProductSpace

open scoped BigOperators InnerProductSpace

universe u v

variable {ι : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sum of the two exchanged inner products equals the sum of the diagonal inner products
minus the inner product of the two differences. -/
-- Proof step: expand `⟪x i - x j, u i - u j⟫_ℝ` and solve the resulting real-valued identity.
private lemma pairwise_inner_exchange_identity
    (x u : ι → H) (i j : ι) :
    ⟪x i, u j⟫_ℝ + ⟪x j, u i⟫_ℝ =
      ⟪x i, u i⟫_ℝ + ⟪x j, u j⟫_ℝ - ⟪x i - x j, u i - u j⟫_ℝ := by
  have h_expand :
      ⟪x i - x j, u i - u j⟫_ℝ =
        ⟪x i, u i⟫_ℝ - ⟪x i, u j⟫_ℝ - ⟪x j, u i⟫_ℝ + ⟪x j, u j⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  nlinarith [h_expand]

/-- For arbitrary real weights, twice the inner product of the two finite weighted sums equals
the symmetric double sum of the weighted exchanged cross terms. -/
-- Proof step: first expand the inner product of the weighted sums into a double sum, then symmetrize the
-- second copy by swapping the finite summation order.
private lemma two_mul_weighted_inner_eq_sum_cross_terms
    (s : Finset ι) (x u : ι → H) (α : ι → ℝ) :
    2 * ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪x i, u j⟫_ℝ + ⟪x j, u i⟫_ℝ) := by
  have h_single :
      ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ =
        ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i, u j⟫_ℝ := by
    -- Expand the two weighted sums using bilinearity of the real inner product.
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  calc
    2 * ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ
        = (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i, u j⟫_ℝ)
            + (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i, u j⟫_ℝ) := by
              rw [h_single]
              ring
    _ = (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i, u j⟫_ℝ)
          + (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x j, u i⟫_ℝ) := by
            congr 1
            -- Commute the second double sum so it matches the exchanged cross term.
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro j hj
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [mul_comm (α i) (α j)]
    _ = ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪x i, u j⟫_ℝ + ⟪x j, u i⟫_ℝ) := by
          -- Repackage the two double sums into a single double sum.
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring

/-- When the weights sum to one, the weighted double sum of the two diagonal contributions
equals twice the weighted sum of diagonal inner products. -/
-- Proof step: separate the two diagonal contributions and use the weight-sum hypothesis on each.
private lemma weighted_double_sum_diagonal_eq_two_mul_sum
    (s : Finset ι) (x u : ι → H) (α : ι → ℝ)
    (hα : (∑ i ∈ s, α i) = 1) :
    ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪x i, u i⟫_ℝ + ⟪x j, u j⟫_ℝ) =
      2 * ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ := by
  calc
    ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪x i, u i⟫_ℝ + ⟪x j, u j⟫_ℝ)
        = (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i, u i⟫_ℝ)
            + (∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x j, u j⟫_ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ) + (∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ) := by
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro i hi
            -- Freeze the `i`-diagonal term and sum the weights over `j`.
            calc
              ∑ j ∈ s, α i * α j * ⟪x i, u i⟫_ℝ
                  = α i * ∑ j ∈ s, α j * ⟪x i, u i⟫_ℝ := by
                      simpa [mul_assoc] using
                        (Finset.mul_sum s (fun j ↦ α j * ⟪x i, u i⟫_ℝ) (α i)).symm
              _ = α i * ((∑ j ∈ s, α j) * ⟪x i, u i⟫_ℝ) := by rw [Finset.sum_mul]
              _ = α i * ⟪x i, u i⟫_ℝ := by rw [hα, one_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro j hj
            -- After commuting the sums, the same collapse applies to the `j`-diagonal term.
            calc
              ∑ i ∈ s, α i * α j * ⟪x j, u j⟫_ℝ
                  = (∑ i ∈ s, α i) * (α j * ⟪x j, u j⟫_ℝ) := by
                      simpa [mul_assoc] using
                        (Finset.sum_mul s (fun i ↦ α i) (α j * ⟪x j, u j⟫_ℝ)).symm
              _ = α j * ⟪x j, u j⟫_ℝ := by rw [hα, one_mul]
    _ = 2 * ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ := by ring

/-- For two finite families in a real inner product space with common real weights summing to
one, the inner product of their weighted affine combinations plus half the weighted double sum
of pairwise difference inner products equals the weighted sum of diagonal inner products. -/
-- Proof sketch: expand the left-hand inner product by bilinearity, rewrite
-- `⟪x i - x j, u i - u j⟫_ℝ`, and use the hypothesis `(∑ i ∈ s, α i) = 1` twice to collapse the
-- double sum of diagonal terms to `2 * ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ`.
public theorem inner_weighted_sum_add_half_pairwise_eq_sum_inner
    (s : Finset ι) (x u : ι → H) (α : ι → ℝ) (hα : (∑ i ∈ s, α i) = 1) :
    ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i - x j, u i - u j⟫_ℝ =
      ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ := by
  have h_two :
      2 * ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ +
          ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i - x j, u i - u j⟫_ℝ =
        2 * ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ := by
    calc
      2 * ⟪∑ i ∈ s, α i • x i, ∑ j ∈ s, α j • u j⟫_ℝ +
          ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i - x j, u i - u j⟫_ℝ
          = (∑ i ∈ s, ∑ j ∈ s, α i * α j *
                (⟪x i, u j⟫_ℝ + ⟪x j, u i⟫_ℝ))
              + ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪x i - x j, u i - u j⟫_ℝ := by
              -- Replace the doubled affine-combination inner product by its symmetric double-sum expansion.
              rw [two_mul_weighted_inner_eq_sum_cross_terms]
      _ = ∑ i ∈ s, ∑ j ∈ s, α i * α j *
            ((⟪x i, u j⟫_ℝ + ⟪x j, u i⟫_ℝ) + ⟪x i - x j, u i - u j⟫_ℝ) := by
              -- Merge the correction term into the same double sum so the pointwise rewrite applies.
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪x i, u i⟫_ℝ + ⟪x j, u j⟫_ℝ) := by
              -- Rewrite each exchanged pair by the diagonal terms from the previous helper lemma.
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [pairwise_inner_exchange_identity]
              ring
      _ = 2 * ∑ i ∈ s, α i * ⟪x i, u i⟫_ℝ :=
            weighted_double_sum_diagonal_eq_two_mul_sum s x u α hα
  -- Divide the doubled identity by `2`.
  linarith

/-- For a finite family in a real inner product space with real weights summing to one, the
squared norm of its weighted affine combination plus half the weighted double sum of pairwise
squared distances equals the weighted sum of the squared norms. -/
-- Proof sketch: apply the mixed inner-product identity to the same family twice, taking `u = x`, and simplify
-- `⟪y, y⟫_ℝ` to `‖y‖ ^ 2` in a real inner product space.
public theorem norm_weighted_sum_sq_add_half_pairwise_eq_sum_norm_sq
    (s : Finset ι) (x : ι → H) (α : ι → ℝ) (hα : (∑ i ∈ s, α i) = 1) :
    ‖∑ i ∈ s, α i • x i‖ ^ (2 : ℕ) +
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖x i - x j‖ ^ (2 : ℕ) =
      ∑ i ∈ s, α i * ‖x i‖ ^ (2 : ℕ) := by
  -- Specialize the mixed identity to `u = x` and rewrite self-inner products as squared norms.
  simpa [real_inner_self_eq_norm_sq] using
    inner_weighted_sum_add_half_pairwise_eq_sum_inner s x x α hα

/-- For real weights summing to one, the weighted sum of squared distances to `c` is the
weighted sum of squared norms minus the squared norm of the weighted barycenter, plus the
squared distance from that barycenter to `c`. -/
public theorem sum_weighted_norm_sub_sq_eq
    (s : Finset ι) (x : ι → H) (w : ι → ℝ) (hw : (∑ i ∈ s, w i) = 1) (c : H) :
    (∑ i ∈ s, w i * ‖x i - c‖ ^ 2) =
      (∑ i ∈ s, w i * ‖x i‖ ^ 2) - ‖∑ i ∈ s, w i • x i‖ ^ 2 +
        ‖(∑ i ∈ s, w i • x i) - c‖ ^ 2 := by
  have htranslate : (∑ i ∈ s, w i • (x i - c)) = (∑ i ∈ s, w i • x i) - c := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  have hshift := norm_weighted_sum_sq_add_half_pairwise_eq_sum_norm_sq
    s (fun i ↦ x i - c) w hw
  simp only [htranslate, sub_sub_sub_cancel_right] at hshift
  linarith [norm_weighted_sum_sq_add_half_pairwise_eq_sum_norm_sq s x w hw]

end InnerProductSpace
