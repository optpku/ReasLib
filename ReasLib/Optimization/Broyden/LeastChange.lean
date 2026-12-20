/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.FrobeniusCoordinates
public import ReasLib.Optimization.Broyden.RankOne
public import ReasLib.Optimization.QuasiNewton.LeastChange
import Mathlib.Tactic.NormNum

/-!
# Frobenius least change for the rank-one Broyden update

For a nonzero step `s`, the rank-one Broyden update is the unique closest matrix
to the current approximation in Frobenius norm among matrices mapping `s` to
the secant vector `y`. Its correction is the outer product of the secant residual
with the step, divided by the squared norm of the step.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Broyden

variable {n : ℕ}

/-- A correction `C` that maps `s` to `r` sends the normalized outer product of `s` with itself
to the scaled outer product of `r` and `s` by left multiplication. -/
private theorem mul_normalizedOuterProduct_of_secant
    {C : Matrix (Fin n) (Fin n) ℝ} {s r : EuclideanSpace ℝ (Fin n)}
    (hCs : Matrix.toEuclideanLin C s = r) :
    C * (((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec s s) =
      ((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec r s := by
  -- Push the feasibility equation through the matrix/right-rank-one multiplication formula.
  calc
    C * (((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec s s)
        = ((dotProduct s s)⁻¹ : ℝ) • (C * Matrix.vecMulVec s s) := by
            rw [Matrix.mul_smul]
    _ = ((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec (Matrix.toEuclideanLin C s) s := by
          simp [Matrix.mul_vecMulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = ((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec r s := by
          rw [hCs]

/-- For a nonzero vector `s`, the normalized rank-one projector onto its span has
Frobenius norm at most one. -/
private theorem frobenius_norm_normalizedOuterProduct_le_one
    (s : EuclideanSpace ℝ (Fin n)) (hs : s ≠ 0) :
    ‖((dotProduct s s)⁻¹ • Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  -- Convert the Gram denominator to `‖s‖²`, then bound the outer-product norm by the product
  -- of the column and row norms.
  have hdot : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm
  have hss : dotProduct s s ≠ 0 := hdot.symm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hdotNonneg : 0 ≤ dotProduct s s := hdot.symm ▸ sq_nonneg ‖s‖
  have hVecEq :
      (Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.replicateCol (Fin 1) s.ofLp * Matrix.replicateRow (Fin 1) s.ofLp :=
    Matrix.vecMulVec_eq (Fin 1) s.ofLp s.ofLp
  have hCol :
      ‖Matrix.replicateCol (Fin 1) s.ofLp‖ = ‖s‖ := by
    -- Read the single-column matrix as the Euclidean vector `s`.
    calc
      ‖Matrix.replicateCol (Fin 1) s.ofLp‖ = ‖WithLp.toLp 2 s.ofLp‖ := by
        exact Matrix.frobenius_norm_replicateCol (ι := Fin 1) s.ofLp
      _ = ‖s‖ := by
        simp
  have hRow :
      ‖Matrix.replicateRow (Fin 1) s.ofLp‖ = ‖s‖ := by
    -- Read the single-row matrix as the same Euclidean vector `s`.
    calc
      ‖Matrix.replicateRow (Fin 1) s.ofLp‖ = ‖WithLp.toLp 2 s.ofLp‖ := by
        exact Matrix.frobenius_norm_replicateRow (ι := Fin 1) s.ofLp
      _ = ‖s‖ := by
        simp
  have hvec :
      ‖(Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖s‖ * ‖s‖ := by
    calc
      ‖(Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ)‖
          = ‖Matrix.replicateCol (Fin 1) s.ofLp * Matrix.replicateRow (Fin 1) s.ofLp‖ := by
              rw [hVecEq]
      _ ≤ ‖Matrix.replicateCol (Fin 1) s.ofLp‖ * ‖Matrix.replicateRow (Fin 1) s.ofLp‖ := by
            exact Matrix.frobenius_norm_mul _ _
      _ = ‖s‖ * ‖s‖ := by
            rw [hCol, hRow]
  have hinvNonneg : 0 ≤ ‖(dotProduct s s)⁻¹‖ := norm_nonneg _
  calc
    ‖((dotProduct s s)⁻¹ • Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ)‖
        = ‖((dotProduct s s)⁻¹ : ℝ)‖ * ‖(Matrix.vecMulVec s s : Matrix (Fin n) (Fin n) ℝ)‖ := by
            rw [norm_smul]
    _ ≤ ‖((dotProduct s s)⁻¹ : ℝ)‖ * (‖s‖ * ‖s‖) := by
          exact mul_le_mul_of_nonneg_left hvec hinvNonneg
    _ = (dotProduct s s)⁻¹ * (dotProduct s s) := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hdotNonneg), ← pow_two, ← hdot]
    _ = 1 := inv_mul_cancel₀ hss

/-- For a nonzero step `s`, the rank-one Broyden update of `B` satisfies the Hessian
secant equation for `s` and `y` and minimizes the Frobenius norm of the change from `B`. -/
theorem rankOneUpdate_isLeastChange
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (hs : s ≠ 0) :
    QuasiNewton.IsLeastChangeHessianUpdate (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖)
      B (broydenRankOneUpdate B s y) s y := by
  refine ⟨?_, ?_⟩
  · -- The primitive Broyden rank-one update already satisfies the secant equation.
    simpa [satisfiesQuasiNewtonEquationHessianForm] using
      broydenRankOneUpdate_mulVec B s y hs
  · intro A hA
    let r : EuclideanSpace ℝ (Fin n) := y - Matrix.toEuclideanLin B s
    let P : Matrix (Fin n) (Fin n) ℝ := (((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec s s)
    have hAs : Matrix.toEuclideanLin A s = y := hA
    have hCorr :
        Matrix.toEuclideanLin (A - B) s = r := by
      -- Rewrite the arbitrary feasible update as a correction solving the same secant residual.
      rw [map_sub, LinearMap.sub_apply, hAs]
    have hProject :
        (A - B) * P = (((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec r s) := by
      simpa [P] using mul_normalizedOuterProduct_of_secant (C := A - B) (s := s) (r := r) hCorr
    have hBroydenCorr :
        broydenRankOneUpdate B s y - B =
          (((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec r s) := by
      -- Normalize the Broyden correction so the competitor comparison is a one-line norm bound.
      rw [broydenRankOneUpdate_eq, add_sub_cancel_left]
    have hProjNorm : ‖P‖ ≤ 1 := frobenius_norm_normalizedOuterProduct_le_one s hs
    calc
      ‖broydenRankOneUpdate B s y - B‖
          = ‖(((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec r s : Matrix (Fin n) (Fin n) ℝ)‖ := by
              rw [hBroydenCorr]
      _ = ‖(A - B) * P‖ := by
            rw [hProject]
      _ ≤ ‖A - B‖ * ‖P‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖A - B‖ * 1 := by
            exact mul_le_mul_of_nonneg_left hProjNorm (norm_nonneg _)
      _ = ‖A - B‖ := mul_one _

/-- For a nonzero step `s`, a matrix equals the rank-one Broyden update of `B` if and
only if it minimizes the Frobenius distance to `B` among matrices satisfying the Hessian
secant equation for `s` and `y`. -/
theorem eq_rankOneUpdate_iff_isLeastChange
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (Bhat : Matrix (Fin n) (Fin n) ℝ) (hs : s ≠ 0) :
    Bhat = broydenRankOneUpdate B s y ↔
      QuasiNewton.IsLeastChangeHessianUpdate (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) B Bhat s y := by
  constructor
  · intro hEq
    rw [hEq]
    exact rankOneUpdate_isLeastChange B s y hs
  · intro hLeast
    have hBroyden :
        QuasiNewton.IsLeastChangeHessianUpdate (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖)
          B (broydenRankOneUpdate B s y) s y :=
      rankOneUpdate_isLeastChange B s y hs
    have hBhatLe :
        ‖Bhat - B‖ ≤ ‖broydenRankOneUpdate B s y - B‖ :=
      hLeast.le_changeMeasure _ hBroyden.secantEquation
    have hBroydenLe :
        ‖broydenRankOneUpdate B s y - B‖ ≤ ‖Bhat - B‖ :=
      hBroyden.le_changeMeasure _ hLeast.secantEquation
    have hNorm :
        ‖Bhat - B‖ = ‖broydenRankOneUpdate B s y - B‖ :=
      le_antisymm hBhatLe hBroydenLe
    by_contra hne
    have hBhatApply : Bhat.mulVec s.ofLp = y.ofLp := hLeast.secantEquation_apply
    have hBroydenApply :
        (broydenRankOneUpdate B s y).mulVec s.ofLp = y.ofLp :=
      hBroyden.secantEquation_apply
    have hMidApply :
        (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • broydenRankOneUpdate B s y).mulVec s.ofLp)
          = y.ofLp := by
      -- The feasible set is affine, so the midpoint of two feasible candidates is still feasible.
      calc
        (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • broydenRankOneUpdate B s y).mulVec s.ofLp)
            = (1 / 2 : ℝ) • Bhat.mulVec s.ofLp +
                (1 / 2 : ℝ) • (broydenRankOneUpdate B s y).mulVec s.ofLp := by
                  simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        _ = (1 / 2 : ℝ) • y.ofLp + (1 / 2 : ℝ) • y.ofLp := by
              rw [hBhatApply, hBroydenApply]
        _ = y.ofLp := by
              rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    have hMidLeast :
        ‖Bhat - B‖ ≤ ‖((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • broydenRankOneUpdate B s y) - B‖ :=
      hLeast.le_changeMeasure_apply _ hMidApply
    have hMidLt :
        ‖((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • broydenRankOneUpdate B s y) - B‖ < ‖Bhat - B‖ := by
      -- Distinct least-change candidates contradict strict convexity of the Frobenius norm.
      exact Matrix.frobenius_norm_midpoint_sub_lt hNorm hne
    exact lt_irrefl _ (lt_of_lt_of_le hMidLt hMidLeast)

end Broyden
