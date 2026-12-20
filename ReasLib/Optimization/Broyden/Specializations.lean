/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.Symmetrized
public import ReasLib.Optimization.DFP.HessianUpdate
public import ReasLib.Optimization.SR1
public import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Specializations of the symmetrized Broyden limit

Choosing the secant residual as the direction in the symmetrized Broyden limit
gives the SR1 Hessian update, including when the residual pairing vanishes.
Further choices recover the DFP and BFGS Hessian updates. The BFGS identification
uses a square-root-scaled combination of the gradient difference and the current
Hessian applied to the step, with a denominator condition implied by the
positive curvature hypotheses.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

namespace Broyden

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Choosing the secant residual as the direction gives the Hessian SR1 update,
including when the residual pairing vanishes. -/
theorem symmetrizedLimit_eq_sr1
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    symmetrizedBroydenLimit B s y (SR1.residual B s y) = SR1.hessianUpdate B s y := by
  rw [symmetrizedLimit_eq_formula, SR1.hessianUpdate_def]
  let r := SR1.residual B s y
  change B + (dotProduct r s)⁻¹ • (Matrix.vecMulVec r r + Matrix.vecMulVec r r) -
    (dotProduct r s / (dotProduct r s) ^ 2) • Matrix.vecMulVec r r =
      B + (dotProduct r s)⁻¹ • Matrix.vecMulVec r r
  by_cases hrs : dotProduct r s = 0
  · simp [hrs]
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    field_simp [hrs]
    ring

/-- For a symmetric matrix, choosing the gradient difference as the direction in the
symmetrized Broyden limit gives the Hessian DFP update. -/
theorem symmetrizedLimit_eq_dfp
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (hB : Matrix.IsSymm B) :
    symmetrizedBroydenLimit B s y y = DFP.update B s y := by
  simpa only [symmetrizedBroydenLimit, div_eq_mul_inv] using
    (DFP.update_eq_residualForm B s y hB).symm

/-- If the curvature ratio is nonnegative and `sᵀBs ≠ 0`, the BFGS affine direction
pairs with the step as the square root of the ratio times `sᵀBs`. -/
theorem bfgsChoice_dotProduct_eq
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hRatio : 0 ≤ dotProduct y s / dotProduct s (B.mulVec s))
    (hBs : dotProduct s (B.mulVec s) ≠ 0) :
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s = w * dotProduct s (B.mulVec s) := by
  let a : ℝ := dotProduct y s
  let b : ℝ := dotProduct s (B.mulVec s)
  let w : ℝ := Real.sqrt (a / b)
  let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
  change dotProduct c s = w * b
  have ha : a = w ^ 2 * b := ((eq_div_iff hBs).1 (Real.sq_sqrt hRatio)).symm
  have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hw_nonneg zero_lt_one)
  calc
    dotProduct c s = (1 / (w + 1)) * a + (w / (w + 1)) * b := by
      change dotProduct
        ((1 / (w + 1)) • (y : ι → ℝ) + (w / (w + 1)) • B.mulVec s) s = _
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (B.mulVec s) s, a, b]
    _ = w * b := by
      rw [ha]
      field_simp [hw1]

/-- The step pairing of the BFGS affine direction is nonzero if `yᵀs ≠ 0`.
When `sᵀBs = 0` or the curvature ratio is negative, the totalized square root
vanishes and the direction equals `y`. -/
theorem bfgsChoice_dotProduct_ne_zero
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hys : dotProduct y s ≠ 0) :
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s ≠ 0 := by
  dsimp only
  by_cases hBs : dotProduct s (B.mulVec s) = 0
  · simpa [hBs] using hys
  · by_cases hRatio : 0 ≤ dotProduct y s / dotProduct s (B.mulVec s)
    · rw [bfgsChoice_dotProduct_eq B s y hRatio hBs]
      exact mul_ne_zero ((Real.sqrt_ne_zero hRatio).2 (div_ne_zero hys hBs)) hBs
    · have hw : Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s)) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hRatio)
      simpa [hw] using hys

/-- The BFGS affine direction has a nonzero step pairing when both curvature
pairings are positive. -/
theorem bfgsChoice_dotProduct_ne_zero_of_pos
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hys : 0 < dotProduct y s) (_hBs : 0 < dotProduct s (B.mulVec s)) :
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s ≠ 0 :=
  bfgsChoice_dotProduct_ne_zero B s y (ne_of_gt hys)

/-- For symmetric `B`, with a nonnegative curvature ratio and both curvature pairings
nonzero, the BFGS affine direction gives the Hessian BFGS update. -/
theorem symmetrizedLimit_eq_bfgs
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hB : Matrix.IsSymm B)
    (hRatio : 0 ≤ dotProduct y s / dotProduct s (B.mulVec s))
    (hys : dotProduct y s ≠ 0) (hBs : dotProduct s (B.mulVec s) ≠ 0) :
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    symmetrizedBroydenLimit B s y c = BFGS.update B s y := by
  let v := B.toEuclideanLin s
  let a : ℝ := dotProduct y s
  let b : ℝ := dotProduct s (B.mulVec s)
  let w : ℝ := Real.sqrt (a / b)
  let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • v
  change symmetrizedBroydenLimit B s y c = BFGS.update B s y
  have hdot : dotProduct c s = w * b := bfgsChoice_dotProduct_eq B s y hRatio hBs
  have ha : a = w ^ 2 * b := ((eq_div_iff hBs).1 (Real.sq_sqrt hRatio)).symm
  have hb : b ≠ 0 := hBs
  have hw : w ≠ 0 := (Real.sqrt_ne_zero hRatio).2 (div_ne_zero hys hBs)
  have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hw_nonneg zero_lt_one)
  have hr : dotProduct (y - v) s = a - b := by
    change dotProduct ((y : ι → ℝ) - B.mulVec s) s = _
    simp only [sub_dotProduct, dotProduct_comm (B.mulVec s) s, a, b]
  rw [symmetrizedLimit_eq_formula, BFGS.update_eq_rankTwoForm,
    hB.mul_vecMulVec_self_mul s]
  change B + (dotProduct c s)⁻¹ • (Matrix.vecMulVec (y - v) c + Matrix.vecMulVec c (y - v)) -
      (dotProduct (y - v) s / (dotProduct c s) ^ 2) • Matrix.vecMulVec c c =
    B + a⁻¹ • Matrix.vecMulVec y y - b⁻¹ • Matrix.vecMulVec v v
  rw [hdot, hr, ha]
  ext i j
  simp only [c, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hb, hw, hw1]
  ring

/-- For a symmetric Hessian approximation with positive curvature pairings, the
BFGS affine choice in the symmetrized Broyden limit gives the Hessian BFGS update. -/
theorem symmetrizedLimit_eq_bfgs_of_pos
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hB : Matrix.IsSymm B)
    (hys : 0 < dotProduct y s) (hBs : 0 < dotProduct s (B.mulVec s)) :
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ ι := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    symmetrizedBroydenLimit B s y c = BFGS.update B s y :=
  symmetrizedLimit_eq_bfgs B s y hB (div_nonneg hys.le hBs.le) hys.ne' hBs.ne'

end Broyden
