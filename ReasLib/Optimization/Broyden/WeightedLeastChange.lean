/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SymmetricSecant
public import ReasLib.Analysis.Matrix.WeightedNorm
public import ReasLib.Optimization.Broyden.Symmetrized
public import ReasLib.Optimization.QuasiNewton.Secant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

/-!
# Weighted least-change characterization of the Broyden update

The symmetrized Broyden update uniquely minimizes the weighted Frobenius
change from a symmetric base matrix among symmetric matrices satisfying
the secant equation. A compatible invertible symmetric weight transforms
the increment problem into a Frobenius-norm minimization with a
transformed secant pair. A positive-definite weight factor also gives a
formulation in which the increment is symmetric and the base matrix is
arbitrary.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Broyden

variable {n : ℕ}

/-- If `M` has unit determinant and `M c = M⁻¹ s`, then applying `M` to `M c` gives `s`. -/
private theorem metricSecantVector_mulVec
    (M : Matrix (Fin n) (Fin n) ℝ) (c s : EuclideanSpace ℝ (Fin n)) (hMdet : IsUnit M.det)
    (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    M.mulVec (M.mulVec c) = s := by
  -- Rewrite `M c` through the inverse-side secant identity and then cancel `M * M⁻¹`.
  calc
    M.mulVec (M.mulVec c) = (M * M⁻¹).mulVec s := by
          rw [hMc]
          exact Matrix.mulVec_mulVec s.ofLp M M⁻¹
    _ = s := by
          rw [Matrix.mul_nonsing_inv M hMdet]
          simp

/-- For symmetric `M` with unit determinant and `M c = M⁻¹ s`, the self-pairing of
`M c` equals the pairing of `c` with `s`. -/
private theorem metricSecantVector_dotProductSelf
    (M : Matrix (Fin n) (Fin n) ℝ) (c s : EuclideanSpace ℝ (Fin n)) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    dotProduct (M.mulVec c) (M.mulVec c) = dotProduct c s := by
  -- Move one factor of `M` across the bilinear pairing and then use `M (M c) = s`.
  calc
    dotProduct (M.mulVec c) (M.mulVec c)
        = dotProduct c (M.transpose.mulVec (M.mulVec c)) := by
            symm
            exact Matrix.dotProduct_transpose_mulVec M c (M.mulVec c)
    _ = dotProduct c (M.mulVec (M.mulVec c)) := by
          simp [hM.eq]
    _ = dotProduct c s := by
          rw [metricSecantVector_mulVec M c s hMdet hMc]

/-- If `M` is symmetric with unit determinant, `M c = M⁻¹ s`, and `cᵀs > 0`,
then `M c` is nonzero. -/
private theorem metricSecantVector_ne_zero
    (M : Matrix (Fin n) (Fin n) ℝ) (c s : EuclideanSpace ℝ (Fin n)) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hcs : 0 < dotProduct c s) (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    M.mulVec c ≠ 0 := by
  -- Positive self-pairing excludes the zero vector.
  have hzsq :
      0 < dotProduct (M.mulVec c) (M.mulVec c) := by
    rw [metricSecantVector_dotProductSelf M c s hM hMdet hMc]
    exact hcs
  intro hz
  simpa [hz] using hzsq.ne'

/-- For symmetric `M` with unit determinant and `M c = M⁻¹ s`, the pairing of the
weighted residual `M (y - B s)` with `M c` equals the pairing of `y - B s` with `s`. -/
private theorem metricResidual_dotProductSecantVector
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n)) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    dotProduct (M.mulVec (y - Matrix.toEuclideanLin B s)) (M.mulVec c) =
      dotProduct (y - Matrix.toEuclideanLin B s) s := by
  -- Move one factor of `M` across the dot product and reuse `M (M c) = s`.
  have hraw :
      dotProduct (M.mulVec (y.ofLp - B.mulVec s.ofLp)) (M.mulVec c) =
        dotProduct (y.ofLp - B.mulVec s.ofLp) s.ofLp := by
    calc
      dotProduct (M.mulVec (y.ofLp - B.mulVec s.ofLp)) (M.mulVec c)
          = dotProduct (M.mulVec c) (M.mulVec (y.ofLp - B.mulVec s.ofLp)) := by
                rw [dotProduct_comm]
      _ = dotProduct (y.ofLp - B.mulVec s.ofLp)
            (M.transpose.mulVec (M.mulVec c)) := by
              exact (Matrix.dotProduct_transpose_mulVec M
                (y.ofLp - B.mulVec s.ofLp) (M.mulVec c)).symm
      _ = dotProduct (y.ofLp - B.mulVec s.ofLp) (M.mulVec (M.mulVec c)) := by
            simp [hM.eq]
      _ = dotProduct (y.ofLp - B.mulVec s.ofLp) s.ofLp := by
            rw [metricSecantVector_mulVec M c s hMdet hMc]
  calc
    dotProduct (M.mulVec (y - Matrix.toEuclideanLin B s)) (M.mulVec c)
        = dotProduct (M.mulVec (y.ofLp - B.mulVec s.ofLp)) (M.mulVec c) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = dotProduct (y.ofLp - B.mulVec s.ofLp) s.ofLp := hraw
    _ = dotProduct (y - Matrix.toEuclideanLin B s) s := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- For symmetric `M` with unit determinant and `M c = M⁻¹ s`, sandwiching the
symmetrized Broyden correction by `M` gives the symmetric secant correction
with prescribed image `M (y - B s)` of `M c`. -/
theorem sandwich_symmetrizedLimit_sub_eq_secantCorrection
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    M * (symmetrizedBroydenLimit B s y c - B) * M =
      Matrix.symmetricSecantCorrection
        (WithLp.toLp 2 (M.mulVec (y - Matrix.toEuclideanLin B s).ofLp))
        (WithLp.toLp 2 (M.mulVec c.ofLp)) := by
  let r : EuclideanSpace ℝ (Fin n) := y - Matrix.toEuclideanLin B s
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec c.ofLp)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec r.ofLp)
  have hVecMulC : Matrix.vecMul c M = M.mulVec c := by
    simpa [hM.eq] using Matrix.vecMul_transpose M c
  have hVecMulR : Matrix.vecMul r M = M.mulVec r := by
    simpa [hM.eq] using Matrix.vecMul_transpose M r
  have hCorrection :
      symmetrizedBroydenLimit B s y c - B =
        (dotProduct c s)⁻¹ • (Matrix.vecMulVec r c + Matrix.vecMulVec c r) -
          (dotProduct r s * (dotProduct c s)⁻¹ * (dotProduct c s)⁻¹) • Matrix.vecMulVec c c := by
    simp [symmetrizedBroydenLimit, r, sub_eq_add_neg, add_left_comm, add_comm]
  have hExpand :
      M * (symmetrizedBroydenLimit B s y c - B) * M =
        (dotProduct c s)⁻¹ • Matrix.vecMulVec (M.mulVec r) (Matrix.vecMul c M) +
          (dotProduct c s)⁻¹ • Matrix.vecMulVec (M.mulVec c) (Matrix.vecMul r M) -
          (dotProduct r s * (dotProduct c s)⁻¹ * (dotProduct c s)⁻¹) •
            Matrix.vecMulVec (M.mulVec c) (Matrix.vecMul c M) := by
    -- Expand the conjugated correction term term-by-term before rewriting the pairings.
    rw [hCorrection]
    simp [Matrix.mul_add, add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, mul_assoc,
      sub_eq_add_neg]
  have hzz : dotProduct z z = dotProduct c s := by
    simpa [z] using metricSecantVector_dotProductSelf M c s hM hMdet hMc
  have huz : dotProduct u z = dotProduct r s := by
    simpa [u, z, r] using metricResidual_dotProductSecantVector B M c s y hM hMdet hMc
  -- Expand the conjugated correction term-by-term and rewrite the scalar pairings through the
  -- transported secant vector `z = M c`.
  rw [hExpand, Matrix.symmetricSecantCorrection]
  rw [hzz, huz, hVecMulC, hVecMulR]
  simp [r, add_mul, sub_eq_add_neg, mul_assoc]

/-- If `B` and `M` are symmetric, `M` has unit determinant, `cᵀs > 0`, and
`M c = M⁻¹ s`, the symmetrized Broyden update has weighted Frobenius change no
larger than that of any symmetric competitor `Bhat` satisfying `Bhat s = y`. -/
theorem symmetrizedLimit_weightedFrobenius_le
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (hB : B.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hcs : 0 < dotProduct c s) (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp)
    (Bhat : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : Bhat.IsSymm)
    (hsecant : satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y) :
    weightedFrobeniusNorm M (symmetrizedBroydenLimit B s y c - B) ≤
      weightedFrobeniusNorm M (Bhat - B) := by
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec c.ofLp)
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec (y - Matrix.toEuclideanLin B s).ofLp)
  let C : Matrix (Fin n) (Fin n) ℝ := M * (Bhat - B) * M
  have hz : z ≠ 0 := by
    intro hz
    apply metricSecantVector_ne_zero M c s hM hMdet hcs hMc
    change z.ofLp = 0
    simp [hz]
  have hBhatApply : Bhat.mulVec s.ofLp = y.ofLp :=
    satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hsecant
  have hC : C.IsSymm := by
    -- Symmetry is preserved by subtracting symmetric matrices and conjugating by a symmetric `M`.
    dsimp [C]
    have hDiff : (Bhat - B).IsSymm := hSymm.sub hB
    rw [Matrix.IsSymm]
    simp [Matrix.transpose_mul, hM.eq, hDiff.eq, mul_assoc]
  have hCz : C.mulVec z.ofLp = r.ofLp := by
    -- Transport the feasible secant equation through the `M`-conjugation.
    have hMz : M.mulVec (M.mulVec c) = s := metricSecantVector_mulVec M c s hMdet hMc
    calc
      C.mulVec z.ofLp = ((M * (Bhat - B)) * M).mulVec (M.mulVec c) := by
        rfl
      _ = (M * (Bhat - B)).mulVec (M.mulVec (M.mulVec c)) := by
            exact (Matrix.mulVec_mulVec (M.mulVec c) (M * (Bhat - B)) M).symm
      _ = (M * (Bhat - B)).mulVec s.ofLp := by
            rw [hMz]
      _ = M.mulVec ((Bhat - B).mulVec s.ofLp) := by
            exact (Matrix.mulVec_mulVec s.ofLp M (Bhat - B)).symm
      _ = M.mulVec (y.ofLp - B.mulVec s.ofLp) := by
            simp [Matrix.sub_mulVec, hBhatApply]
      _ = r.ofLp := by
            simp [r]
  have hProjection :
      M * (symmetrizedBroydenLimit B s y c - B) * M = Matrix.symmetricSecantCorrection r z :=
    sandwich_symmetrizedLimit_sub_eq_secantCorrection B M c s y hM hMdet hMc
  have hCompare :
      ‖Matrix.symmetricSecantCorrection r z‖ ≤ ‖C‖ :=
    Matrix.symmetricSecantCorrection_frobenius_le (r := r) (z := z) hz hC hCz
  -- Rewrite both transported corrections back into the weighted objective.
  rw [weightedFrobeniusNorm_eq, weightedFrobeniusNorm_eq, hProjection]
  exact hCompare

/-- If `B` and `M` are symmetric, `M` has unit determinant, `cᵀs > 0`, and
`M c = M⁻¹ s`, the symmetrized Broyden update is symmetric, sends `s` to `y`,
and uniquely minimizes the weighted Frobenius change from `B` among symmetric
matrices sending `s` to `y`. -/
theorem symmetrizedLimit_isUniqueWeightedMinimizer
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (hB : B.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hcs : 0 < dotProduct c s) (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    let Bbar := symmetrizedBroydenLimit B s y c
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Bhat ↦ weightedFrobeniusNorm M (Bhat - B)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Bhat | Bhat.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y}
    (Bbar.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bbar.toEuclideanLin s y) ∧
      IsMinOn objective feasibleSet Bbar ∧
      ∀ Bhat : Matrix (Fin n) (Fin n) ℝ, Bhat ∈ feasibleSet →
        IsMinOn objective feasibleSet Bhat → Bhat = Bbar := by
  let Bbar := symmetrizedBroydenLimit B s y c
  let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Bhat ↦ weightedFrobeniusNorm M (Bhat - B)
  let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Bhat | Bhat.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y}
  have hcs0 : dotProduct c s ≠ 0 := ne_of_gt hcs
  have hFeasible : Bbar.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bbar.toEuclideanLin s y := by
    -- Package the existing symmetry and secant owners once so the minimization proof stays flat.
    refine ⟨?_, ?_⟩
    · simpa [Bbar] using symmetrizedBroydenLimit_isSymm hB s y c
    · exact symmetrizedBroydenLimit_mulVec B s y c hcs0
  have hMin : IsMinOn objective feasibleSet Bbar := by
    -- The comparison theorem gives the pointwise minimization inequality on the feasible set.
    refine isMinOn_iff.mpr ?_
    intro Bhat hBhat
    exact symmetrizedLimit_weightedFrobenius_le
      B M c s y hB hM hMdet hcs hMc Bhat hBhat.1 hBhat.2
  refine ⟨hFeasible, hMin, ?_⟩
  intro Bhat hBhatFeasible hBhatMin
  by_contra hne
  have hEqNorm : objective Bhat = objective Bbar :=
    le_antisymm (hBhatMin hFeasible) (hMin hBhatFeasible)
  have hMidFeasible :
      (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • Bbar).IsSymm ∧
        satisfiesQuasiNewtonEquationHessianForm
          (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • Bbar).toEuclideanLin) s y) := by
    constructor
    · -- Symmetry is preserved by affine combinations.
      exact (hBhatFeasible.1.smul (1 / 2 : ℝ)).add (hFeasible.1.smul (1 / 2 : ℝ))
    · -- The feasible secant set is affine, so midpoint competitors remain feasible.
      rw [satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff]
      calc
        (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • Bbar).mulVec s.ofLp)
            = (1 / 2 : ℝ) • Bhat.mulVec s.ofLp + (1 / 2 : ℝ) • Bbar.mulVec s.ofLp := by
                simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        _ = (1 / 2 : ℝ) • y.ofLp + (1 / 2 : ℝ) • y.ofLp := by
              rw [satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hBhatFeasible.2,
                satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hFeasible.2]
        _ = y.ofLp := by
              ext i
              simp
              ring
  have hMidLt : objective (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • Bbar)) < objective Bhat := by
    -- Equal objective values force strict midpoint descent unless the two minimizers coincide.
    simpa [objective] using
      Matrix.weightedFrobeniusNorm_midpoint_lt_of_distinct M Bhat Bbar B hMdet hEqNorm hne
  have hMidGe : objective Bhat ≤ objective (((1 / 2 : ℝ) • Bhat + (1 / 2 : ℝ) • Bbar)) :=
    hBhatMin hMidFeasible
  exact (lt_irrefl _ <| lt_of_lt_of_le hMidLt hMidGe)

/-- If `B` and `M` are symmetric, `M` has unit determinant, `cᵀs > 0`, and
`M c = M⁻¹ s`, a symmetric matrix sending `s` to `y` with the same weighted
Frobenius change from `B` as the symmetrized Broyden update equals that update. -/
theorem eq_symmetrizedLimit_of_weightedFrobenius_eq
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (hB : B.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hcs : 0 < dotProduct c s) (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp)
    (Bhat : Matrix (Fin n) (Fin n) ℝ) (hSymm : Bhat.IsSymm)
    (hsecant : satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y)
    (heq :
      weightedFrobeniusNorm M (Bhat - B) =
        weightedFrobeniusNorm M (symmetrizedBroydenLimit B s y c - B)) :
    Bhat = symmetrizedBroydenLimit B s y c := by
  let Bbar := symmetrizedBroydenLimit B s y c
  let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun A ↦ weightedFrobeniusNorm M (A - B)
  let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | A.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm A.toEuclideanLin s y}
  have hMain :=
    symmetrizedLimit_isUniqueWeightedMinimizer B M c s y hB hM hMdet hcs hMc
  have hBhatMin : IsMinOn objective feasibleSet Bhat := by
    -- Equality with the PSB objective value upgrades the feasible competitor to another minimizer.
    refine isMinOn_iff.mpr ?_
    intro A hA
    calc
      objective Bhat = objective Bbar := by
        simpa [objective, Bbar] using heq
      _ ≤ objective A := by
            simpa [Bbar, objective, feasibleSet] using hMain.2.1 hA
  -- The uniqueness clause of the main theorem now forces coincidence with the PSB update.
  exact hMain.2.2 Bhat (by simpa [feasibleSet] using And.intro hSymm hsecant) hBhatMin

/-- If `B` and `M` are symmetric, `M` has unit determinant, `cᵀs > 0`, and
`M c = M⁻¹ s`, the symmetrized Broyden update minimizes the weighted Frobenius
change from `B` over symmetric matrices sending `s` to `y`. -/
theorem symmetrizedLimit_isMinOn_weightedFrobenius
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (hB : B.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hcs : 0 < dotProduct c s) (hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp) :
    let Bbar := symmetrizedBroydenLimit B s y c
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Bhat ↦ weightedFrobeniusNorm M (Bhat - B)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Bhat | Bhat.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y}
    IsMinOn objective feasibleSet Bbar := by
  -- The minimizer statement is the middle conjunct of the main uniqueness theorem.
  simpa using
    (symmetrizedLimit_isUniqueWeightedMinimizer
      B M c s y hB hM hMdet hcs hMc).2.1

section

open Matrix

/-- A positive-definite matrix `T` with `(T * Tᵀ).mulVec s = v` satisfies
`T⁻¹.mulVec v = T.mulVec s`. -/
private lemma inv_mulVec_eq_of_posDef
    {T : Matrix (Fin n) (Fin n) ℝ} {s v : EuclideanSpace ℝ (Fin n)}
    (hTpos : T.PosDef) (hTv : (T * Tᵀ).mulVec s = v) :
    T⁻¹.mulVec v = T.mulVec s := by
  -- Positive definiteness supplies symmetry and a unit determinant.
  have hTsymm : T.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hTpos.isHermitian
  have hTdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hTpos.isUnit
  calc
    T⁻¹.mulVec v = T⁻¹.mulVec ((T * Tᵀ).mulVec s) := by rw [hTv]
    _ = (T⁻¹ * (T * Tᵀ)).mulVec s := by rw [Matrix.mulVec_mulVec]
    _ = Tᵀ.mulVec s := by rw [T.nonsing_inv_mul_cancel_left Tᵀ hTdet]
    _ = T.mulVec s := by rw [hTsymm.eq]

/-- A competitor `Bnext` has symmetric increment from `B` and sends `s` to `y`
exactly when its increment is symmetric and sends `s` to the residual `y - B s`. -/
private lemma increment_feasible_iff
    (B Bnext : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    ((Bnext - B).IsSymm ∧ Bnext.mulVec s = y) ↔
      ((Bnext - B).IsSymm ∧
        satisfiesQuasiNewtonEquationHessianForm (Bnext - B).toEuclideanLin s
          (y - Matrix.toEuclideanLin B s)) := by
  constructor
  · intro h
    rcases h with ⟨hSymm, hSecant⟩
    refine ⟨hSymm, ?_⟩
    -- Rewrite the secant equation for the increment matrix `Bnext - B`.
    refine satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mpr ?_
    calc
      (Bnext - B).mulVec s.ofLp = Bnext.mulVec s.ofLp - B.mulVec s.ofLp := by
        simp [Matrix.sub_mulVec]
      _ = y.ofLp - B.mulVec s.ofLp := by rw [hSecant]
      _ = (y - Matrix.toEuclideanLin B s).ofLp := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · intro h
    rcases h with ⟨hSymm, hSecant⟩
    refine ⟨hSymm, ?_⟩
    -- Add back the action of the base matrix.
    have hMulVec :
        (Bnext - B).mulVec s.ofLp = (y - Matrix.toEuclideanLin B s).ofLp :=
      satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hSecant
    have hAddMulVec :
        Bnext.mulVec s.ofLp = (Bnext - B).mulVec s.ofLp + B.mulVec s.ofLp := by
      have hSubMulVec :
          (Bnext - B).mulVec s.ofLp = Bnext.mulVec s.ofLp - B.mulVec s.ofLp := by
        simp [Matrix.sub_mulVec]
      have hShift := congrArg (fun z ↦ z + B.mulVec s.ofLp) hSubMulVec
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hShift.symm
    calc
      Bnext.mulVec s.ofLp = (Bnext - B).mulVec s.ofLp + B.mulVec s.ofLp := hAddMulVec
      _ = (y - Matrix.toEuclideanLin B s).ofLp + B.mulVec s.ofLp := by rw [hMulVec]
      _ = y.ofLp := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg, add_left_comm,
          add_comm]

/-- Subtracting the base matrix `B` from its symmetrized Broyden update gives
the zero-base update with secant right-hand side `y - B s`. -/
private lemma symmetrizedLimit_sub_eq_zeroBase
    (B : Matrix (Fin n) (Fin n) ℝ) (s y v : EuclideanSpace ℝ (Fin n)) :
    symmetrizedBroydenLimit B s y v - B =
      symmetrizedBroydenLimit (0 : Matrix (Fin n) (Fin n) ℝ) s (y - Matrix.toEuclideanLin B s) v := by
  -- The explicit corrections have the same secant residual.
  ext i j
  simp [symmetrizedBroydenLimit, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
  ring

/-- If `sᵀv > 0`, `T` is positive definite, and `(T * Tᵀ).mulVec s = v`,
the symmetrized Broyden update from `B` is the unique minimizer of the Frobenius norm
of `Bnext - B` sandwiched by `T⁻¹` on both sides. Competitors `Bnext` have symmetric
increments from `B` and send `s` to `y`. -/
theorem symmetrizedLimit_isUniqueWeightedMinimizer_of_posDef
    (B T : Matrix (Fin n) (Fin n) ℝ) (s v y : EuclideanSpace ℝ (Fin n))
    (hsv : 0 < dotProduct s v)
    (hTpos : T.PosDef)
    (hTv : (T * Tᵀ).mulVec s = v) :
    let Bbar := symmetrizedBroydenLimit B s y v
    let δ : Matrix (Fin n) (Fin n) ℝ → ℝ := weightedFrobeniusNorm T⁻¹
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Bnext | (Bnext - B).IsSymm ∧ Bnext.mulVec s = y}
    Bbar ∈ feasibleSet ∧
      IsMinOn (fun Bnext ↦ δ (Bnext - B)) feasibleSet Bbar ∧
      ∀ Bnext ∈ feasibleSet, δ (Bnext - B) = δ (Bbar - B) → Bnext = Bbar := by
  dsimp
  let r : EuclideanSpace ℝ (Fin n) := y - Matrix.toEuclideanLin B s
  let Δbar : Matrix (Fin n) (Fin n) ℝ := symmetrizedBroydenLimit (0 : Matrix (Fin n) (Fin n) ℝ) s r v
  let zeroBaseFeasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Δ | Δ.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Δ.toEuclideanLin s r}
  have hvs : 0 < dotProduct v s := by
    simpa [dotProduct_comm] using hsv
  have hvs_ne : dotProduct v s ≠ 0 := ne_of_gt hvs
  have hTsymm : T.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hTpos.isHermitian
  have hTinvSymm : (T⁻¹).IsSymm := hTsymm.inv
  have hTdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hTpos.isUnit
  have hTinvDet : IsUnit (T⁻¹).det := Matrix.isUnit_nonsing_inv_det (A := T) hTdet
  have hTinvv : T⁻¹.mulVec v = T.mulVec s :=
    inv_mulVec_eq_of_posDef hTpos hTv
  have hMc : T⁻¹.mulVec v = (T⁻¹)⁻¹.mulVec s := by
    -- Double inversion recovers the original weight.
    calc
      T⁻¹.mulVec v = T.mulVec s := hTinvv
      _ = (T⁻¹)⁻¹.mulVec s := by
        rw [Matrix.nonsing_inv_nonsing_inv (A := T) hTdet]
  have hDeltaEq :
      symmetrizedBroydenLimit B s y v - B = Δbar := by
    simpa [Δbar, r] using symmetrizedLimit_sub_eq_zeroBase B s y v
  have hDeltaFeasible :
      Δbar ∈ zeroBaseFeasibleSet := by
    refine ⟨?_, ?_⟩
    · -- The zero-base update is symmetric because the zero matrix is symmetric.
      simpa [Δbar] using
        (symmetrizedBroydenLimit_isSymm (B := (0 : Matrix (Fin n) (Fin n) ℝ)) (by simp) s r v)
    · -- The zero-base update sends the secant vector to the residual.
      refine satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mpr ?_
      have hMul :
          Matrix.toEuclideanLin (symmetrizedBroydenLimit (0 : Matrix (Fin n) (Fin n) ℝ) s r v) s = r :=
        symmetrizedBroydenLimit_mulVec (B := (0 : Matrix (Fin n) (Fin n) ℝ)) (s := s) (y := r) (c := v) hvs_ne
      simpa [Δbar, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hMul
  have hMapsTo :
      Set.MapsTo (fun Bnext : Matrix (Fin n) (Fin n) ℝ ↦ Bnext - B)
        {Bnext | (Bnext - B).IsSymm ∧ Bnext.mulVec s = y}
        zeroBaseFeasibleSet := by
    intro Bnext hBnext
    exact (increment_feasible_iff B Bnext s y).mp hBnext
  have hMinZero :
      IsMinOn (fun Δ : Matrix (Fin n) (Fin n) ℝ ↦ weightedFrobeniusNorm T⁻¹ Δ) zeroBaseFeasibleSet Δbar := by
    -- Apply weighted minimization to the zero-base correction problem.
    simpa [zeroBaseFeasibleSet, Δbar, r, sub_zero] using
      (symmetrizedLimit_isMinOn_weightedFrobenius
        (B := (0 : Matrix (Fin n) (Fin n) ℝ)) (M := T⁻¹) (c := v) (s := s) (y := r)
        (hB := by simp) (hM := hTinvSymm) (hMdet := hTinvDet)
        (hcs := hvs) (hMc := hMc))
  have hBbarMem :
      symmetrizedBroydenLimit B s y v ∈ {Bnext | (Bnext - B).IsSymm ∧ Bnext.mulVec s = y} := by
    -- Transport feasibility back to the original base matrix.
    refine (increment_feasible_iff B (symmetrizedBroydenLimit B s y v) s y).mpr ?_
    simpa [zeroBaseFeasibleSet, hDeltaEq] using hDeltaFeasible
  have hMinTarget :
      IsMinOn
        (fun Bnext : Matrix (Fin n) (Fin n) ℝ ↦ weightedFrobeniusNorm T⁻¹ (Bnext - B))
        {Bnext | (Bnext - B).IsSymm ∧ Bnext.mulVec s = y}
        (symmetrizedBroydenLimit B s y v) := by
    -- Pull back the zero-base minimizer along `Bnext ↦ Bnext - B`.
    convert hMinZero.comp_of_mapsTo hMapsTo hDeltaEq using 1
    ext Bnext
    rfl
  refine ⟨hBbarMem, hMinTarget, ?_⟩
  intro Bnext hBnext hEq
  have hBnextZero :
      (Bnext - B) ∈ zeroBaseFeasibleSet :=
    hMapsTo hBnext
  have hDeltaUnique :
      Bnext - B = Δbar := by
    -- Equality of the weighted objectives forces equality with the zero-base minimizer.
    apply eq_symmetrizedLimit_of_weightedFrobenius_eq
      (B := (0 : Matrix (Fin n) (Fin n) ℝ)) (M := T⁻¹) (c := v) (s := s) (y := r)
      (hB := by simp) (hM := hTinvSymm) (hMdet := hTinvDet)
      (hcs := hvs) (hMc := hMc)
    · exact hBnextZero.1
    · exact hBnextZero.2
    · simpa [Δbar, r, hDeltaEq, sub_zero] using hEq
  -- Add back the base matrix to recover equality of the competitors.
  have hShifted :
      Bnext = Δbar + B := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X + B) hDeltaUnique
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  calc
    Bnext = Δbar + B := hShifted
    _ = symmetrizedBroydenLimit B s y v := by
      have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X + B) hDeltaEq.symm
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

end

end Broyden
