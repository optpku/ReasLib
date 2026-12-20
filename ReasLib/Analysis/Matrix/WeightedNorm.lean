/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Norm
import ReasLib.Analysis.Matrix.FrobeniusCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Weighted matrix norms

Multiplying a real square matrix on both sides by a weight matrix defines a pullback
of either the Frobenius norm or the Euclidean operator norm. A positive definite weight
gives a matrix norm in either case. An invertible weight also preserves the strict
midpoint inequality for distinct matrices at the same weighted Frobenius distance
from a fixed center.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapters 1 and 5.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

section

open scoped Matrix.Norms.Frobenius

/-- The weighted Frobenius function for a square matrix `M` sends `A` to the
Frobenius norm of `M * A * M`. -/
noncomputable def weightedFrobeniusNorm {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ → ℝ :=
  fun A ↦ ‖M * A * M‖

/-- The weighted Frobenius norm is `‖M A M‖_F`. -/
theorem weightedFrobeniusNorm_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobeniusNorm M A = ‖M * A * M‖ :=
  rfl

namespace Matrix

/-- With a unit determinant weight `M`, the Frobenius norm of `M * A * M` vanishes
exactly when `A = 0`. -/
theorem weightedFrobeniusNorm_eq_zero_iff {n : ℕ}
    (M A : Matrix (Fin n) (Fin n) ℝ) (hMdet : IsUnit M.det) :
    weightedFrobeniusNorm M A = 0 ↔ A = 0 := by
  obtain ⟨U, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hMdet
  rw [weightedFrobeniusNorm_eq, norm_eq_zero]
  constructor
  · intro h
    have hCancel := congrArg
      (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) * X *
        (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ)) h
    simpa [_root_.mul_assoc] using hCancel
  · rintro rfl
    simp

/-- For a weight `M` with unit determinant, the midpoint of distinct matrices `A₁` and `A₂`
at equal weighted Frobenius distances from `B` is strictly closer to `B`. -/
theorem weightedFrobeniusNorm_midpoint_lt_of_distinct {n : ℕ}
    (M A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) (hMdet : IsUnit M.det)
    (hNorm :
      weightedFrobeniusNorm M (A₁ - B) =
        weightedFrobeniusNorm M (A₂ - B))
    (hne : A₁ ≠ A₂) :
    weightedFrobeniusNorm M (((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) - B) <
      weightedFrobeniusNorm M (A₁ - B) := by
  let conj : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun A ↦ M * A * M
  have hNorm' : ‖conj (A₁ - B)‖ = ‖conj (A₂ - B)‖ := by
    simpa [conj, weightedFrobeniusNorm_eq] using hNorm
  have hne' : conj A₁ ≠ conj A₂ := by
    intro hEq
    have hZero :
        weightedFrobeniusNorm M (A₁ - A₂) = 0 := by
      rw [weightedFrobeniusNorm_eq]
      have hSub : conj (A₁ - A₂) = 0 := by
        calc
          conj (A₁ - A₂) = conj A₁ - conj A₂ := by
            simp [conj, Matrix.mul_sub, Matrix.sub_mul]
          _ = 0 := by
                exact sub_eq_zero.mpr hEq
      simpa [conj] using congrArg norm hSub
    have hSubZero : A₁ - A₂ = 0 :=
      (weightedFrobeniusNorm_eq_zero_iff M (A₁ - A₂) hMdet).1 hZero
    exact hne (sub_eq_zero.mp hSubZero)
  have hMid :=
    frobenius_norm_midpoint_sub_lt
      (A₁ := conj A₁) (A₂ := conj A₂) (B := conj B)
      (by simpa [conj, Matrix.mul_sub, Matrix.sub_mul] using hNorm') hne'
  -- Expand the conjugated midpoint once so the strict Frobenius inequality becomes the desired
  -- weighted inequality.
  simpa [conj, weightedFrobeniusNorm_eq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using hMid

/-- A positive definite weight defines a matrix norm through the weighted
Frobenius norm. -/
theorem weightedFrobeniusNorm_isMatrixNorm_of_posDef {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hPosDef : M.PosDef) :
    IsMatrixNorm (weightedFrobeniusNorm M) := by
  -- the key point is not positivity itself, but invertibility of the weight.
  obtain ⟨U, rfl⟩ := hPosDef.isUnit
  change IsMatrixNorm
    (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      ‖(↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)‖)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    -- Nonnegativity is inherited from the ambient norm.
    exact norm_nonneg _
  · intro A
    constructor
    · intro h
      -- Conjugating by the inverse unit recovers `A` from the zero image.
      have hzero :
          ((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)) = 0 :=
        norm_eq_zero.mp h
      have hzero2 :
          (↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *
              (((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ))) *
              (↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 0 := by
        rw [hzero]
        simp
      simpa [mul_assoc] using hzero2
    · intro hA
      simp [hA]
  · intro a A
    -- Scalar homogeneity passes through the conjugation map.
    simpa [mul_assoc] using
      norm_smul a
        ((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ))
  · intro A B
    -- The conjugation map is linear, so the triangle inequality is inherited from the norm.
    simpa [mul_add, add_mul, mul_assoc] using
      norm_add_le
        (((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)))
        (((↑U : Matrix (Fin n) (Fin n) ℝ) * B * (↑U : Matrix (Fin n) (Fin n) ℝ)))

end Matrix

end

section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- The weighted Euclidean operator norm function for a square matrix `M` sends `A`
to the Euclidean operator norm of `M * A * M`. -/
noncomputable def weightedL2MatrixNorm {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ → ℝ :=
  fun A ↦ ‖M * A * M‖

/-- The weighted `ℓ₂` matrix norm is `‖M A M‖₂`. -/
theorem weightedL2MatrixNorm_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    weightedL2MatrixNorm M A = ‖M * A * M‖ :=
  rfl

/-- A positive definite weight defines a matrix norm through the weighted `ℓ₂` norm. -/
theorem weightedL2MatrixNorm_isMatrixNorm_of_posDef {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hPosDef : M.PosDef) :
    IsMatrixNorm (weightedL2MatrixNorm M) := by
  -- as in the Frobenius case, invertibility of the weight is the decisive fact.
  obtain ⟨U, rfl⟩ := hPosDef.isUnit
  change IsMatrixNorm
    (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      ‖(↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)‖)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    -- Nonnegativity is inherited from the ambient `ℓ₂` operator norm.
    exact norm_nonneg _
  · intro A
    constructor
    · intro h
      -- Conjugating by the inverse unit recovers `A` from the zero image.
      have hzero :
          ((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)) = 0 :=
        norm_eq_zero.mp h
      have hzero2 :
          (↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *
              (((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ))) *
              (↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 0 := by
        rw [hzero]
        simp
      simpa [mul_assoc] using hzero2
    · intro hA
      simp [hA]
  · intro a A
    -- Scalar homogeneity passes through the conjugation map.
    simpa [mul_assoc] using
      norm_smul a
        ((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ))
  · intro A B
    -- The conjugation map is linear, so the triangle inequality is inherited from the norm.
    simpa [mul_add, add_mul, mul_assoc] using
      norm_add_le
        (((↑U : Matrix (Fin n) (Fin n) ℝ) * A * (↑U : Matrix (Fin n) (Fin n) ℝ)))
        (((↑U : Matrix (Fin n) (Fin n) ℝ) * B * (↑U : Matrix (Fin n) (Fin n) ℝ)))

end Matrix

end
