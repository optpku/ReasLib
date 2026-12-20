/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.NonnegProjection
public import ReasLib.Optimization.Problems.MatrixFactorization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projected NMF loss decrease -/

public section

open scoped BigOperators Matrix.Norms.Frobenius

universe u v w

variable {rows : Type u} {rank : Type v} {cols : Type w}
  [Fintype rows] [Fintype rank] [Fintype cols]

/-- The trace pairing gives the cross term in a squared Frobenius norm. -/
private lemma Matrix.frobeniusSq_add (R D : Matrix rows cols ℝ) :
    ‖R + D‖ ^ 2 = ‖R‖ ^ 2 + 2 * trace (R * D.transpose) + ‖D‖ ^ 2 := by
  -- Expand the real square at each entry and collect the three sums.
  simp only [frobenius_norm_sq_eq_sum_sq, trace_mul_transpose_eq_sum, Matrix.add_apply, add_sq,
    Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]

/-- Right multiplication moves across the trace pairing by transpose. -/
private lemma Matrix.trace_mul_right (R : Matrix rows cols ℝ) (D : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) :
    trace (R * (D * Y).transpose) = trace ((R * Y.transpose) * D.transpose) := by
  -- Transpose the product, then reassociate inside the trace.
  rw [transpose_mul, Matrix.mul_assoc]

/-- Clamping a scalar gradient step gives a nonpositive projection
residual paired with its displacement from a feasible point. -/
private lemma clampGradientStep (x g c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) :
    let p := max 0 (x - c⁻¹ * g)
    g * (p - x) ≤ -(c * (p - x) ^ 2) := by
  intro p
  let center := x - c⁻¹ * g
  -- A nonnegative center is unchanged; otherwise the displacement is −x.
  have hnormal : (p - center) * (p - x) ≤ 0 := by
    have hp : p = max 0 center := rfl
    by_cases hu : 0 ≤ center
    · rw [hp, max_eq_right hu, sub_self, zero_mul]
    · rw [hp, max_eq_left (le_of_not_ge hu), zero_sub, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (le_of_not_ge hu)) (neg_nonpos.mpr hx)
  -- Clearing the positive coefficient exposes the gradient and squared displacement.
  have hclear : c * (p - center) = c * (p - x) + g := by
    calc
      c * (p - center) = c * (p - x) + (c * c⁻¹) * g := by
        dsimp only [center]
        ring
      _ = c * (p - x) + g := by rw [mul_inv_cancel₀ hc.ne', one_mul]
  have hscaled := mul_nonpos_of_nonneg_of_nonpos hc.le hnormal
  rw [← mul_assoc, hclear] at hscaled
  linarith only [hscaled]

/-- The projected matrix displacement pairs with the gradient by at
most minus the coefficient times its squared norm. -/
private lemma Matrix.trace_projectedStep_le (X G P : Matrix rows rank ℝ) (c : ℝ)
    (hX : X ∈ (Set.Ici (0 : ℝ)).matrix) (hc : 0 < c)
    (hP : P = (X - c⁻¹ • G).projNonneg) :
    trace (G * (P - X).transpose) ≤ -(c * ‖P - X‖ ^ 2) := by
  -- Rewrite the two sides as sums and use the scalar clamp estimate coordinatewise.
  rw [← neg_mul, trace_mul_transpose_eq_sum, frobenius_norm_sq_eq_sum_sq]
  simp only [Finset.mul_sum, Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hp : P i j = max 0 (X i j - c⁻¹ * G i j) := by
    rw [hP, projNonneg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hp, neg_mul]
  exact clampGradientStep (X i j) (G i j) c (Set.mem_matrix.mp hX i j) hc

/-- The least-squares loss increment consists of the gradient pairing
and a quadratic remainder in the projected displacement. -/
private lemma NMF.loss_leftIncrement (A : Matrix rows cols ℝ) (X P : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) :
    loss A P Y = loss A X Y + Matrix.trace (leftGradient A X Y * (P - X).transpose) +
      (1 / 2) * ‖(P - X) * Y‖ ^ 2 := by
  -- Express the new residual as the old residual plus the product of the displacement.
  have hres : P * Y - A = (X * Y - A) + (P - X) * Y := by
    rw [Matrix.sub_mul]
    abel
  calc
    loss A P Y = (1 / 2) * ‖(X * Y - A) + (P - X) * Y‖ ^ 2 := by
      rw [loss_def, norm_sub_rev, hres]
    _ = loss A X Y + Matrix.trace (leftGradient A X Y * (P - X).transpose) +
        (1 / 2) * ‖(P - X) * Y‖ ^ 2 := by
      rw [Matrix.frobeniusSq_add, Matrix.trace_mul_right, loss_def, norm_sub_rev A,
        leftGradient_def]
      ring

/-- A projected update of an entrywise nonnegative left factor decreases the
least-squares loss by at least `c / 2` times the squared Frobenius displacement when
`c > 0` bounds the right factor's Gram norm. -/
theorem NMF.loss_projectedLeft_le (A : Matrix rows cols ℝ) (X P : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) (c : ℝ) (hX : X ∈ (Set.Ici (0 : ℝ)).matrix)
    (hc : 0 < c) (hgram : ‖Y * Y.transpose‖ ≤ c)
    (hP : P = (X - c⁻¹ • leftGradient A X Y).projNonneg) :
    loss A P Y ≤ loss A X Y - (c / 2) * ‖P - X‖ ^ 2 := by
  -- The negative projection term outweighs the quadratic remainder by half the step cost.
  have hlinear := Matrix.trace_projectedStep_le X (leftGradient A X Y) P c hX hc hP
  have hquad := (Matrix.frobenius_norm_sq_mul_le_gram (P - X) Y).trans
    (mul_le_mul_of_nonneg_right hgram (sq_nonneg ‖P - X‖))
  rw [loss_leftIncrement A X P Y]
  linarith only [hlinear, hquad]

/-- Transposition preserves the factorization loss and reverses the
factor order. -/
private lemma NMF.loss_transpose_swap (A : Matrix rows cols ℝ) (X : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) : loss A.transpose Y.transpose X.transpose = loss A X Y := by
  -- The transposed residual has the same Frobenius norm.
  rw [loss_def, loss_def, ← Matrix.transpose_mul, ← Matrix.transpose_sub,
    Matrix.frobenius_norm_transpose]

omit [Fintype cols] in
/-- The right gradient transposes to the left gradient of the
transposed factorization. -/
private lemma NMF.rightGradient_transpose (A : Matrix rows cols ℝ) (X : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) :
    (rightGradient A X Y).transpose = leftGradient A.transpose Y.transpose X.transpose := by
  -- Transpose each matrix product in the residual formula.
  simp only [rightGradient, leftGradient, Matrix.transpose_mul, Matrix.transpose_sub]

omit [Fintype rows] [Fintype cols] in
/-- Entrywise projection onto the nonnegative cone commutes with
transposition. -/
private lemma Matrix.projNonneg_transpose (U : Matrix rows cols ℝ) :
    U.projNonneg.transpose = U.transpose.projNonneg := by
  -- Both sides clamp the entry at the reversed pair of indices.
  ext i j
  simp only [transpose_apply, projNonneg_apply]

omit [Fintype cols] in
/-- A projected right update transposes to a projected left update. -/
private lemma NMF.projectedRight_transpose (A : Matrix rows cols ℝ) (X : Matrix rows rank ℝ)
    (Y : Matrix rank cols ℝ) (d : ℝ) :
    (Y - d⁻¹ • rightGradient A X Y).projNonneg.transpose =
      (Y.transpose - d⁻¹ • leftGradient A.transpose Y.transpose X.transpose).projNonneg := by
  -- Transport the gradient center and then the entrywise projection.
  rw [Matrix.projNonneg_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    rightGradient_transpose]

/-- A projected update of an entrywise nonnegative right factor decreases the
least-squares loss by at least `d / 2` times the squared Frobenius displacement when
`d > 0` bounds the left factor's Gram norm. -/
theorem NMF.loss_projectedRight_le (A : Matrix rows cols ℝ) (X : Matrix rows rank ℝ)
    (Y Q : Matrix rank cols ℝ) (d : ℝ) (hY : Y ∈ (Set.Ici (0 : ℝ)).matrix)
    (hd : 0 < d) (hgram : ‖X * X.transpose‖ ≤ d)
    (hQ : Q = (Y - d⁻¹ • rightGradient A X Y).projNonneg) :
    loss A X Q ≤ loss A X Y - (d / 2) * ‖Q - Y‖ ^ 2 := by
  -- Apply the left estimate to the transposed problem, with the same coefficient.
  have hcone : Y.transpose ∈ (Set.Ici (0 : ℝ)).matrix :=
    Set.mem_matrix.mpr fun i j ↦ Set.mem_matrix.mp hY j i
  have hmodulus : ‖X.transpose * X.transpose.transpose‖ ≤ d := by
    simpa only [Matrix.transpose_transpose, ← Matrix.frobenius_norm_mul_transpose_eq_transpose_mul X] using hgram
  have hproject : Q.transpose =
      (Y.transpose - d⁻¹ • leftGradient A.transpose Y.transpose X.transpose).projNonneg := by
    rw [hQ, projectedRight_transpose]
  have hleft := loss_projectedLeft_le A.transpose Y.transpose Q.transpose X.transpose d
    hcone hd hmodulus hproject
  simpa only [loss_transpose_swap, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose]
    using hleft

/-- For entrywise nonnegative factors, the ordered projected updates at positive,
uninflated Gram moduli decrease the loss by at least the sum of the squared Frobenius
displacements weighted by half of their respective moduli. The right update uses the
new left factor. -/
theorem NMF.projectedDecreaseAtModuli (A : Matrix rows cols ℝ)
    (X : Matrix rows rank ℝ) (Y : Matrix rank cols ℝ)
    (hX : X ∈ (Set.Ici (0 : ℝ)).matrix) (hY : Y ∈ (Set.Ici (0 : ℝ)).matrix) :
    let c := ‖Y * Y.transpose‖
    let Xnext := (X - c⁻¹ • leftGradient A X Y).projNonneg
    let d := ‖Xnext * Xnext.transpose‖
    let Ynext := (Y - d⁻¹ • rightGradient A Xnext Y).projNonneg
    0 < c → 0 < d →
      loss A Xnext Ynext ≤
        loss A X Y - (c / 2) * ‖Xnext - X‖ ^ 2 - (d / 2) * ‖Ynext - Y‖ ^ 2 := by
  intro c Xnext d Ynext hc hd
  -- Chain the two block estimates through the loss with only the left factor updated.
  have hleft := loss_projectedLeft_le A X Xnext Y c hX hc le_rfl rfl
  have hright := loss_projectedRight_le A Xnext Y Ynext d hY hd le_rfl rfl
  exact hright.trans (sub_le_sub_right hleft _)
