/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Matrix.FrobeniusCoordinates
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import ReasLib.Analysis.Matrix.Frobenius
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric secant corrections

Given a nonzero vector `z` and a target vector `r`, the explicit symmetric rank-two
correction sends `z` to `r`. It is Frobenius-orthogonal to every symmetric matrix
annihilating `z`. Differences between feasible matrices annihilate `z`, so this
orthogonality proves that the correction has minimum Frobenius norm among symmetric
matrices satisfying the secant condition.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 5.
-/

public section

open scoped BigOperators Matrix.Norms.Frobenius

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The symmetric rank-two secant correction for the prescribed image `r` of `z`.
The inverse self-pairing formula is defined for all `z`, giving zero at `z = 0`. -/
@[expose] noncomputable def symmetricSecantCorrection (r z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (dotProduct z z)⁻¹ • (Matrix.vecMulVec r z + Matrix.vecMulVec z r) -
    (dotProduct r z * (dotProduct z z)⁻¹ * (dotProduct z z)⁻¹) • Matrix.vecMulVec z z

/-- The explicit rank-two secant correction is symmetric for every pair of vectors. -/
theorem symmetricSecantCorrection_isSymm
    (r z : EuclideanSpace ℝ ι) :
    (symmetricSecantCorrection r z).IsSymm := by
  -- The projection formula is manifestly symmetric entrywise.
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [symmetricSecantCorrection, Matrix.vecMulVec_apply, sub_eq_add_neg,
    add_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]

/-- The symmetric secant correction sends a nonzero vector `z` to the prescribed vector `r`. -/
theorem symmetricSecantCorrection_mulVec
    (r z : EuclideanSpace ℝ ι) (hz : z ≠ 0) :
    (symmetricSecantCorrection r z).mulVec z.ofLp = r.ofLp := by
  have hzLp : z.ofLp ≠ 0 := by simpa using hz
  have hzz : dotProduct z.ofLp z.ofLp ≠ 0 := fun hzero ↦ hzLp (dotProduct_self_eq_zero.mp hzero)
  ext i
  simp [symmetricSecantCorrection, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  field_simp [hzz]
  ring

/-- The dot product of the Euclidean entry vectors of `A` and `B` is `Tr(Aᵀ B)`. -/
private theorem frobeniusEuclidean_dotProduct_eq_trace (A B : Matrix ι ι ℝ) :
    dotProduct (frobeniusEuclidean A).ofLp (frobeniusEuclidean B).ofLp =
      (A.transpose * B).trace := by
  rw [trace_transpose_mul_eq_sum_entrywise_mul]
  simp [dotProduct, Fintype.sum_prod_type, frobeniusEuclidean_apply]

/-- A symmetric matrix killing `z` is Frobenius-orthogonal to the symmetric secant
correction for `r` and `z`. -/
theorem symmetricSecantCorrection_trace_mul_eq_zero
    {r z : EuclideanSpace ℝ ι} {D : Matrix ι ι ℝ}
    (hD : D.IsSymm) (hDz : D.mulVec z.ofLp = 0) :
    (((symmetricSecantCorrection r z).transpose) * D).trace = 0 := by
  have hTraceRz :
      (((Matrix.vecMulVec r z).transpose) * D).trace = 0 := by
    -- Cycle the rank-one factor to the right so the trace only sees `D.mulVec z`.
    calc
      (((Matrix.vecMulVec r z).transpose) * D).trace
          = (D * (Matrix.vecMulVec r z).transpose).trace := by
              rw [Matrix.trace_mul_comm]
      _ = (D * Matrix.vecMulVec z r).trace := by
            simp
      _ = (Matrix.vecMulVec (D.mulVec z.ofLp) r).trace := by
            rw [Matrix.mul_vecMulVec]
      _ = dotProduct r (D.mulVec z.ofLp) := by
            simp [Matrix.trace_vecMulVec, dotProduct_comm]
      _ = 0 := by
            simp [hDz]
  have hTraceZr :
      (((Matrix.vecMulVec z r).transpose) * D).trace = 0 := by
    -- Symmetry of `D` moves the surviving factor back onto the same killed vector `z`.
    calc
      (((Matrix.vecMulVec z r).transpose) * D).trace
          = (D * (Matrix.vecMulVec z r).transpose).trace := by
              rw [Matrix.trace_mul_comm]
      _ = (D * Matrix.vecMulVec r z).trace := by
            simp
      _ = (Matrix.vecMulVec (D.mulVec r.ofLp) z).trace := by
            rw [Matrix.mul_vecMulVec]
      _ = dotProduct z (D.mulVec r.ofLp) := by
            simp [Matrix.trace_vecMulVec, dotProduct_comm]
      _ = dotProduct r (D.mulVec z.ofLp) := by
            simpa [hD.eq] using Matrix.dotProduct_transpose_mulVec D z r
      _ = dotProduct (D.mulVec z.ofLp) r := by
            rw [dotProduct_comm]
      _ = 0 := by
            simp [hDz]
  have hTraceZz :
      (((Matrix.vecMulVec z z).transpose) * D).trace = 0 := by
    -- The final rank-one term vanishes because both slots hit the killed vector `z`.
    calc
      (((Matrix.vecMulVec z z).transpose) * D).trace
          = (D * (Matrix.vecMulVec z z).transpose).trace := by
              rw [Matrix.trace_mul_comm]
      _ = (D * Matrix.vecMulVec z z).trace := by
            simp
      _ = (Matrix.vecMulVec (D.mulVec z.ofLp) z).trace := by
            rw [Matrix.mul_vecMulVec]
      _ = dotProduct z (D.mulVec z.ofLp) := by
            simp [Matrix.trace_vecMulVec, dotProduct_comm]
      _ = 0 := by
            simp [hDz]
  let a : ℝ := (dotProduct z z)⁻¹
  let b : ℝ := dotProduct r z * a * a
  let U : Matrix ι ι ℝ := Matrix.vecMulVec r z
  let V : Matrix ι ι ℝ := Matrix.vecMulVec z r
  let W : Matrix ι ι ℝ := Matrix.vecMulVec z z
  have hExpand :
      (((symmetricSecantCorrection r z).transpose) * D).trace =
        (a • (U.transpose * D)).trace + (a • (V.transpose * D)).trace +
          ((-b) • (W.transpose * D)).trace := by
    -- Flatten the transpose and trace through the rank-one decomposition once.
    simp [symmetricSecantCorrection, a, b, U, V, W, sub_eq_add_neg,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_smul, add_assoc]
  -- After rewriting the trace through the rank-one decomposition, each scalar multiple vanishes.
  rw [hExpand, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    hTraceRz, hTraceZr, hTraceZz]
  ring

/-- Among symmetric matrices sending the nonzero vector `z` to `r`, the symmetric
secant correction has minimal Frobenius norm. -/
theorem symmetricSecantCorrection_frobenius_le
    {r z : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hz : z ≠ 0)
    (hC : C.IsSymm) (hCz : C.mulVec z.ofLp = r.ofLp) :
    ‖symmetricSecantCorrection r z‖ ≤ ‖C‖ := by
  let P := symmetricSecantCorrection r z
  let D := C - P
  have hP : P.IsSymm := symmetricSecantCorrection_isSymm r z
  have hPz : P.mulVec z.ofLp = r.ofLp := symmetricSecantCorrection_mulVec r z hz
  have hD : D.IsSymm := hC.sub hP
  have hDz : D.mulVec z.ofLp = 0 := by
    -- The residual lies in the tangent space of the feasible affine set.
    calc
      D.mulVec z.ofLp = C.mulVec z.ofLp - P.mulVec z.ofLp := by
        simp [D, Matrix.sub_mulVec]
      _ = r.ofLp - r.ofLp := by
            rw [hCz, hPz]
      _ = 0 := by
            simp
  have hOrth :
      dotProduct (frobeniusEuclidean P).ofLp (frobeniusEuclidean D).ofLp = 0 := by
    -- The mixed Frobenius term is exactly the trace certificate from the previous lemma.
    simpa [P, frobeniusEuclidean_dotProduct_eq_trace] using
      symmetricSecantCorrection_trace_mul_eq_zero (r := r) (z := z) hD hDz
  have hInner :
      inner ℝ (frobeniusEuclidean P) (frobeniusEuclidean D) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct_comm] using hOrth
  have hVecAdd :
      frobeniusEuclidean (P + D) = frobeniusEuclidean P + frobeniusEuclidean D := by
    -- Entry vectorization is linear in the matrix argument.
    exact frobeniusEuclidean.map_add P D
  have hPyth :
      ‖frobeniusEuclidean (P + D)‖ * ‖frobeniusEuclidean (P + D)‖ =
        ‖frobeniusEuclidean P‖ * ‖frobeniusEuclidean P‖ +
          ‖frobeniusEuclidean D‖ * ‖frobeniusEuclidean D‖ := by
    -- Orthogonality in the entry vectorization gives the Pythagorean identity.
    rw [hVecAdd]
    simpa using
      norm_add_sq_eq_norm_sq_add_norm_sq_real (x := frobeniusEuclidean P) (y := frobeniusEuclidean D)
        hInner
  have hSq :
      ‖C‖ * ‖C‖ = ‖P‖ * ‖P‖ + ‖D‖ * ‖D‖ := by
    -- Translate the vectorized Pythagorean identity back to the Frobenius norm.
    calc
      ‖C‖ * ‖C‖ = ‖P + D‖ * ‖P + D‖ := by
        have hSplit : C = P + D := by
          simp [P, D, sub_eq_add_neg, add_left_comm]
        rw [hSplit]
      _ = ‖frobeniusEuclidean (P + D)‖ * ‖frobeniusEuclidean (P + D)‖ := by
            simp only [LinearIsometryEquiv.norm_map]
      _ = ‖frobeniusEuclidean P‖ * ‖frobeniusEuclidean P‖ +
            ‖frobeniusEuclidean D‖ * ‖frobeniusEuclidean D‖ := hPyth
      _ = ‖P‖ * ‖P‖ + ‖D‖ * ‖D‖ := by
            simp only [LinearIsometryEquiv.norm_map]
  have hDsqNonneg : 0 ≤ ‖D‖ * ‖D‖ := by
    nlinarith [norm_nonneg D]
  have hLeSq : ‖P‖ * ‖P‖ ≤ ‖C‖ * ‖C‖ := by
    nlinarith [hSq, hDsqNonneg]
  -- The squared comparison upgrades to the norm comparison because both norms are nonnegative.
  nlinarith [hLeSq, norm_nonneg P, norm_nonneg C]

end Matrix
