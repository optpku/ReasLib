/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.Analysis.Convex.SupportFunction
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dual norms induced by positive definite matrices

The Euclidean pairing in a positive definite matrix geometry is represented by
multiplication by the inverse matrix. Its dual norm is the inverse quadratic-form
square root, with reciprocal weights for positive diagonal matrices.
-/

@[expose] public section

open Matrix
open SupportFunction
open Metric
open scoped BigOperators

noncomputable section

variable {n : ℕ}

namespace Matrix

/-- The dual norm of the Euclidean pairing functional `y ↦ xᵀ y` when `ℝ^n` is endowed with the
`Q`-norm induced by a positive definite matrix `Q`. -/
abbrev qDualNorm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) : ℝ :=
  @dualNorm (Fin n → ℝ) (Q.toNormedAddCommGroup hQ)
    (Q.toInnerProductSpace hQ.posSemidef).toNormedSpace inferInstance
    (dotProductBilin ℝ ℝ x)

/-- The Euclidean pairing `xᵀ y` is represented in the `Q`-geometry by the vector `Q⁻¹ x`. -/
theorem qInner_invMulVec_eq_dotProduct
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    Q.qInner hQ (Q⁻¹.mulVec x) y = dotProduct x y := by
  have hQsymm : Q.IsSymm := by
    simpa using! hQ.1.eq
  have hQInvsymm : Q⁻¹.IsSymm := hQsymm.inv
  -- Rewrite the weighted inner product to the quadratic form and cancel `Q⁻¹ * Q = 1`.
  calc
    Q.qInner hQ (Q⁻¹.mulVec x) y = dotProduct (Q⁻¹.mulVec x) (Q.mulVec y) := by
      rw [qInner_eq_dotProduct_mulVec_of_posDef]
    _ = (Q⁻¹.mulVec x) ᵥ* Q ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec]
    _ = x ᵥ* ((Q⁻¹)ᵀ * Q) ⬝ᵥ y := by
      rw [Matrix.vecMul_mulVec]
    _ = x ᵥ* (Q⁻¹ * Q) ⬝ᵥ y := by
      rw [hQInvsymm.eq]
    _ = x ᵥ* (1 : Matrix (Fin n) (Fin n) ℝ) ⬝ᵥ y := by
      rw [Matrix.nonsing_inv_mul _ (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)]
    _ = dotProduct x y := by
      rw [Matrix.vecMul_one]

/-- For a positive definite matrix, the `Q`-norm of `Q⁻¹ x` is `√(xᵀ Q⁻¹ x)`. -/
theorem qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ (Q⁻¹.mulVec x) = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
  -- Express the norm by its quadratic form, then cancel `Q * Q⁻¹ = 1`.
  calc
    Q.qNorm hQ (Q⁻¹.mulVec x) =
        Real.sqrt (dotProduct (Q⁻¹.mulVec x) (Q.mulVec (Q⁻¹.mulVec x))) := by
      rw [norm_eq_sqrt_dotProduct_mulVec_of_posDef]
    _ = Real.sqrt (dotProduct (Q⁻¹.mulVec x) x) := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hQ.isUnit), Matrix.one_mulVec]
    _ = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
      rw [dotProduct_comm]

end Matrix

/-- A diagonal quadratic form expands to a weighted sum of squares. -/
private lemma dotProduct_diagonal_mulVec_eq_sum_weight_mul_sq
    (w x : Fin n → ℝ) :
    dotProduct x ((diagonal w).mulVec x) = ∑ i, w i * x i ^ (2 : ℕ) := by
  -- Expand the diagonal action and the dot product coordinatewise.
  simp [dotProduct, Matrix.mulVec_diagonal, pow_two, mul_left_comm]

/-- For positive weights, the inverse diagonal quadratic form expands with reciprocal
weights. -/
private lemma dotProduct_invDiagonal_mulVec_eq_sum_invWeight_mul_sq
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    dotProduct x ((diagonal w)⁻¹.mulVec x) = ∑ i, (w i)⁻¹ * x i ^ (2 : ℕ) := by
  have hwRingInverse : Ring.inverse w = fun i ↦ (w i)⁻¹ := by
    obtain ⟨u, hu⟩ : IsUnit w := by
      rw [Pi.isUnit_iff]
      intro i
      exact isUnit_iff_ne_zero.mpr (hw i).ne'
    ext i
    calc
      Ring.inverse w i = (↑u⁻¹ : Fin n → ℝ) i := by
        simpa [hu] using congrArg (fun f : Fin n → ℝ ↦ f i) (Ring.inverse_unit u)
      _ = (w i)⁻¹ := by
        simp [hu]
  -- Reduce the inverse diagonal matrix to the coordinatewise reciprocal diagonal.
  rw [Matrix.inv_diagonal, hwRingInverse]
  simp [dotProduct, Matrix.mulVec_diagonal, pow_two, mul_assoc, mul_comm]

/-- For a positive definite matrix `Q`, the dual norm of the Euclidean pairing functional
`y ↦ xᵀ y` in the `Q`-geometry is `√(xᵀ Q⁻¹ x)`. -/
theorem dual_qNorm_eq_sqrt_dotProduct_inv_mulVec
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
  let qNormed := Q.toNormedAddCommGroup hQ
  let qInnerSpace := Q.toInnerProductSpace hQ.posSemidef
  let g := @innerSL ℝ (Fin n → ℝ) _ qNormed.toSeminormedAddCommGroup qInnerSpace
    (Q⁻¹.mulVec x)
  let f := @ContinuousLinearMap.toLinearMap ℝ ℝ _ _ _ (Fin n → ℝ)
    qNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    _ ℝ _ _ _ _ g
  have hrepr : f = dotProductBilin ℝ ℝ x := by
    apply LinearMap.ext
    intro y
    exact Q.qInner_invMulVec_eq_dotProduct hQ x y
  calc
    Q.qDualNorm hQ x =
        @dualNorm (Fin n → ℝ) qNormed qInnerSpace.toNormedSpace inferInstance
          f := by rw [hrepr]
    _ = ‖g‖ :=
      @dualNorm_coeStrongDual_eq_norm (Fin n → ℝ) qNormed qInnerSpace.toNormedSpace
        inferInstance g
    _ = Q.qNorm hQ (Q⁻¹.mulVec x) :=
      @innerSL_apply_norm ℝ (Fin n → ℝ) _ qNormed.toSeminormedAddCommGroup qInnerSpace
        (Q⁻¹.mulVec x)
    _ = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) :=
      Q.qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec hQ x

/-- In the `Q`-geometry, the Euclidean pairing functional `y ↦ xᵀ y` is represented by
`Q⁻¹ x`, so its dual norm is the `Q`-norm of that representing vector. -/
theorem dual_qNorm_eq_qNorm_invMulVec
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Q.qNorm hQ (Q⁻¹.mulVec x) := by
  -- Reuse the square-root formula on both sides of the desired identity.
  calc
    Q.qDualNorm hQ x = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
      rw [dual_qNorm_eq_sqrt_dotProduct_inv_mulVec]
    _ = Q.qNorm hQ (Q⁻¹.mulVec x) := by
      rw [Matrix.qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec]

/-- In the `Q`-geometry, the dual norm of the Euclidean pairing functional is the `Q⁻¹`-norm of
the coefficient vector. -/
theorem dual_qNorm_eq_inv_qNorm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Q⁻¹.qNorm hQ.inv x := by
  -- Rewrite both norms to the same quadratic-form square root.
  calc
    Q.qDualNorm hQ x = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
      rw [dual_qNorm_eq_sqrt_dotProduct_inv_mulVec]
    _ = Q⁻¹.qNorm hQ.inv x := by
      symm
      rw [norm_eq_sqrt_dotProduct_mulVec_of_posDef]

-- Proof sketch: specialize the quadratic-form expression for the norm induced by a positive
-- definite matrix to `Q = diagonal w`, then simplify `mulVec_diagonal` and `dotProduct`.
/-- For a diagonal positive definite matrix, the induced `Q`-norm is the weighted Euclidean norm
`√(∑ i, w i x_i^2)`. -/
theorem diagonal_qNorm_eq_sqrt_sum_weight_mul_sq
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (diagonal w).qNorm (PosDef.diagonal hw) x =
      Real.sqrt (∑ i, w i * x i ^ (2 : ℕ)) := by
  -- Specialize the general quadratic-form norm identity to a diagonal matrix.
  calc
    (diagonal w).qNorm (PosDef.diagonal hw) x =
        Real.sqrt (dotProduct x ((diagonal w).mulVec x)) := by
      rw [norm_eq_sqrt_dotProduct_mulVec_of_posDef]
    _ = Real.sqrt (∑ i, w i * x i ^ (2 : ℕ)) := by
      rw [dotProduct_diagonal_mulVec_eq_sum_weight_mul_sq]

-- Proof sketch: apply `dual_qNorm_eq_sqrt_dotProduct_inv_mulVec` with `Q = diagonal w`, rewrite
-- `(diagonal w)⁻¹` as the diagonal matrix with entries `w i` inverted, and simplify
-- `mulVec_diagonal` and `dotProduct`.
/-- For a diagonal positive definite matrix, the dual norm of the Euclidean pairing functional
`y ↦ xᵀ y` is `√(∑ i, (1 / w i) x_i^2)`. -/
theorem dual_diagonal_qNorm_eq_sqrt_sum_invWeight_mul_sq
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (diagonal w).qDualNorm (PosDef.diagonal hw) x =
      Real.sqrt (∑ i, (w i)⁻¹ * x i ^ (2 : ℕ)) := by
  -- Reduce the diagonal dual norm to the inverse-weighted quadratic form.
  calc
    (diagonal w).qDualNorm (PosDef.diagonal hw) x =
        Real.sqrt (dotProduct x (((diagonal w)⁻¹).mulVec x)) := by
      rw [dual_qNorm_eq_sqrt_dotProduct_inv_mulVec (diagonal w) (PosDef.diagonal hw) x]
    _ = Real.sqrt (∑ i, (w i)⁻¹ * x i ^ (2 : ℕ)) := by
      rw [dotProduct_invDiagonal_mulVec_eq_sum_invWeight_mul_sq w hw x]


namespace Matrix

section

variable {n : ℕ}

/-- The support function of a positive-definite quadratic unit ball is the inverse quadratic-form square root. -/
theorem support_function_posDef_unit_ball_eq_sqrt_dotProduct_inv_mulVec
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (y : Fin n → ℝ) :
    support_function {x : Fin n → ℝ | Q.qNorm hQ x ≤ 1} (dotProductBilin ℝ ℝ y) =
      (Real.sqrt (dotProduct y (Q⁻¹.mulVec y)) : EReal) := by
  let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
  -- Local instance justification (proof-local temporary data): the matrix-induced seminorm is the temporary geometry used to apply the generic support theorem.
  letI := qSeminormed
  let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
  -- Local instance justification (proof-local temporary data): the matrix-induced norm is the temporary geometry used to apply the generic support theorem.
  letI := qNormed
  -- Local instance justification (proof-local temporary data): this metric instance is induced by the temporary matrix norm for the closed-ball API.
  letI : PseudoMetricSpace (Fin n → ℝ) := qNormed.toSeminormedAddCommGroup.toPseudoMetricSpace
  -- Local instance justification (proof-local temporary data): this norm instance exposes the temporary matrix norm to the ball notation.
  letI : Norm (Fin n → ℝ) := qNormed.toNorm
  -- Local instance justification (proof-local temporary data): this inner-product instance is the matrix-induced structure required by the generic dual-norm theorem.
  letI : InnerProductSpace ℝ (Fin n → ℝ) := Q.toInnerProductSpace hQ.posSemidef
  have hunitBall : (closedBall (0 : Fin n → ℝ) 1) = {x : Fin n → ℝ | ‖x‖ ≤ 1} := by
    ext x
    simp [dist_eq_norm]
  have hqBall :
      {x : Fin n → ℝ | Q.qNorm hQ x ≤ 1} = {x : Fin n → ℝ | ‖x‖ ≤ 1} := by
    ext x
    simp [Matrix.qNorm]
  calc
    support_function {x : Fin n → ℝ | Q.qNorm hQ x ≤ 1} (dotProductBilin ℝ ℝ y) =
        support_function {x : Fin n → ℝ | ‖x‖ ≤ 1} (dotProductBilin ℝ ℝ y) := by
      rw [hqBall]
    _ = support_function (closedBall (0 : Fin n → ℝ) 1) (dotProductBilin ℝ ℝ y) := by
      rw [hunitBall]
    _ =
        (dualNorm (dotProductBilin ℝ ℝ y) : EReal) := by
      simpa using
        _root_.SupportFunction.support_function_unit_ball_eq_dualNorm (dotProductBilin ℝ ℝ y)
    _ = (Real.sqrt (dotProduct y (Q⁻¹.mulVec y)) : EReal) := by
      exact_mod_cast dual_qNorm_eq_sqrt_dotProduct_inv_mulVec Q hQ y

end

end Matrix
