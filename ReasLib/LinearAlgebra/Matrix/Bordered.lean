/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Inversion of bordered matrices

For a real matrix formed by bordering `B` with a column `b`, its transpose,
and a scalar `β`, the scalar Schur complement is `β - bᵀ B⁻¹ b`. If `B`
is invertible, the bordered matrix is invertible exactly when this scalar is nonzero.

When `B` is also symmetric, the inverse is the block diagonal matrix with
blocks `B⁻¹` and zero plus a rank-one correction. The correction is the outer
product of `[B⁻¹ b; -1]` with itself, divided by the scalar Schur complement.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 11.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

noncomputable section

variable {n : ℕ}

/-- The scalar Schur complement `β - bᵀ B⁻¹ b` of the upper-left block `B`. -/
def borderedSchurComplement (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) : ℝ :=
  β - dotProduct b.ofLp (B⁻¹ *ᵥ b.ofLp)

/-- The bordered matrix `[[B, b], [bᵀ, β]]`, with `b` as a single column and `bᵀ` as a single row. -/
def bordered (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  fromBlocks B (replicateCol (Fin 1) b.ofLp) (replicateRow (Fin 1) b.ofLp) (of fun _ _ ↦ β)

/-- The vector obtained by appending `-1` to `B⁻¹ b`. Its self outer product gives the
rank-one correction in the inverse of a symmetric bordered matrix. -/
def borderedRankOneVector (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin 1) :=
  WithLp.toLp 2 <| Sum.elim (B⁻¹ *ᵥ b.ofLp) (fun _ ↦ (-1 : ℝ))

/-- The original coordinates of the bordered correction vector are those of `B⁻¹ b`. -/
@[simp] theorem borderedRankOneVector_inl (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    borderedRankOneVector B b (Sum.inl i) = (B⁻¹ *ᵥ b.ofLp) i :=
  rfl

/-- The appended coordinate of the bordered correction vector is `-1`. -/
@[simp] theorem borderedRankOneVector_inr (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin 1) :
    borderedRankOneVector B b (Sum.inr i) = (-1 : ℝ) :=
  rfl

/-- The single entry of the Schur block for a bordered matrix is the scalar Schur complement
`β - bᵀ B⁻¹ b`. -/
theorem bordered_schurBlock_eq (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) :
    (of fun _ _ ↦ β) - replicateRow (Fin 1) b.ofLp * B⁻¹ * replicateCol (Fin 1) b.ofLp =
      of (fun _ _ ↦ borderedSchurComplement B b β) := by
  rw [Matrix.mul_assoc, ← replicateCol_mulVec]
  ext i j
  simp [borderedSchurComplement]

/-- For symmetric `B`, the row action `bᵀ B⁻¹` has the same coordinates as `B⁻¹ b`. -/
private theorem vecMul_nonsingInv_eq_mulVec_of_isSymm
    (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (hBsym : B.IsSymm) :
    b.ofLp ᵥ* B⁻¹ = B⁻¹ *ᵥ b.ofLp := by
  calc
    b.ofLp ᵥ* B⁻¹ = b.ofLp ᵥ* (B⁻¹)ᵀ := by rw [hBsym.inv.eq]
    _ = B⁻¹ *ᵥ b.ofLp := by rw [Matrix.vecMul_transpose]

/-- For symmetric `B`, the block correction after extracting the scalar Schur factor
is the self outer product of the vector formed by appending `-1` to `B⁻¹ b`. -/
private theorem bordered_rank_one_correction_eq
    (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (hBsym : B.IsSymm) :
    fromBlocks
      (B⁻¹ * replicateCol (Fin 1) b.ofLp * replicateRow (Fin 1) b.ofLp * B⁻¹)
      (-(B⁻¹ * replicateCol (Fin 1) b.ofLp))
      (-(replicateRow (Fin 1) b.ofLp * B⁻¹))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      vecMulVec (borderedRankOneVector B b) (borderedRankOneVector B b) := by
  have hRow : replicateRow (Fin 1) b.ofLp * B⁻¹ = replicateRow (Fin 1) (B⁻¹ *ᵥ b.ofLp) := by
    rw [← replicateRow_vecMul, vecMul_nonsingInv_eq_mulVec_of_isSymm B b hBsym]
  -- Normalize the row and column blocks, then compare the four blocks entrywise.
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, hRow]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.mul_apply, Matrix.vecMulVec]
  · simp [Matrix.vecMulVec]
  · simp [Matrix.vecMulVec]
  · have hij : i = j := Subsingleton.elim _ _
    simp [Matrix.vecMulVec, hij]

/-- For invertible `B`, the bordered matrix is invertible exactly when
`β - bᵀ B⁻¹ b` is nonzero. The criterion holds for arbitrary invertible `B`. -/
theorem isUnit_bordered_iff (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (hB : IsUnit B) :
    IsUnit (bordered B b β) ↔ borderedSchurComplement B b β ≠ 0 := by
  have iB : Invertible B := hB.unit.invertible
  have hBlocks :
      IsUnit (bordered B b β) ↔
        IsUnit ((of fun _ _ ↦ β) - replicateRow (Fin 1) b.ofLp * B⁻¹ *
          replicateCol (Fin 1) b.ofLp) := by
    simpa only [bordered, invOf_eq_nonsing_inv] using
      (@isUnit_fromBlocks_iff_of_invertible₁₁ _ _ _ _ _ _ _ _
        B (replicateCol (Fin 1) b.ofLp) (replicateRow (Fin 1) b.ofLp) (of fun _ _ ↦ β) iB)
  rw [hBlocks, bordered_schurBlock_eq, isUnit_iff_isUnit_det, det_fin_one]
  exact isUnit_iff_ne_zero

/-- If `B` is symmetric and invertible and the bordered matrix is invertible, its inverse
is the block diagonal matrix with blocks `B⁻¹` and zero plus the self outer product of
`[B⁻¹ b; -1]` scaled by the reciprocal of the scalar Schur complement. -/
theorem inv_bordered_eq (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (hBsym : B.IsSymm) (hB : IsUnit B) (hBordered : IsUnit (bordered B b β)) :
    (bordered B b β)⁻¹ =
      fromBlocks B⁻¹ 0 0 0 +
        (borderedSchurComplement B b β)⁻¹ •
          vecMulVec (borderedRankOneVector B b) (borderedRankOneVector B b) := by
  let C := replicateCol (Fin 1) b.ofLp
  let R := replicateRow (Fin 1) b.ofLp
  let D : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ β
  let s : ℝ := (borderedSchurComplement B b β)⁻¹
  let S : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ s
  have iB : Invertible B := hB.unit.invertible
  have hSchurEq : D - R * B⁻¹ * C = of (fun _ _ ↦ borderedSchurComplement B b β) :=
    bordered_schurBlock_eq B b β
  have hSchurNonzero := (isUnit_bordered_iff B b β hB).mp hBordered
  have hSchurUnit : IsUnit (D - R * iB.invOf * C) := by
    -- Transport invertibility of the scalar complement to the singleton Schur block.
    rw [show iB.invOf = B⁻¹ from @invOf_eq_nonsing_inv _ _ _ _ _ B iB,
      hSchurEq, isUnit_iff_isUnit_det, det_fin_one]
    exact isUnit_iff_ne_zero.mpr hSchurNonzero
  have iSchur : Invertible (D - R * iB.invOf * C) := hSchurUnit.unit.invertible
  have iBordered : Invertible (fromBlocks B C R D) := hBordered.unit.invertible
  have hInv :
      (bordered B b β)⁻¹ =
        fromBlocks (B⁻¹ + B⁻¹ * C * S * R * B⁻¹) (-(B⁻¹ * C * S)) (-(S * R * B⁻¹)) S := by
    -- Apply the block inverse formula and identify the singleton inverse block.
    have hInvOf := @invOf_fromBlocks₁₁_eq _ _ _ _ _ _ _ _ B C R D iB iSchur iBordered
    simp only [invOf_eq_nonsing_inv] at hInvOf
    have hSchurInv : (of (fun _ _ ↦ borderedSchurComplement B b β) :
        Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = S := by
      rw [inv_subsingleton]
      ext i j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      simp [S, s, Ring.inverse_eq_inv]
    rw [hSchurEq, hSchurInv] at hInvOf
    exact hInvOf
  have hScalarOne : S = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    -- The unique `1 × 1` matrix with entry `s` is `s` times the identity.
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    simp [S, hij]
  have hReshape :
      Matrix.fromBlocks
          (B⁻¹ + B⁻¹ * C * S * R * B⁻¹)
          (-(B⁻¹ * C * S))
          (-(S * R * B⁻¹))
          S =
        Matrix.fromBlocks
          (B⁻¹ + s • (B⁻¹ * C * R * B⁻¹))
          (s • (-(B⁻¹ * C)))
          (s • (-(R * B⁻¹)))
          (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    -- Rewrite multiplication by the `1 × 1` scalar block as ordinary scalar multiplication.
    rw [hScalarOne]
    have hTopLeft :
        B⁻¹ + B⁻¹ * C * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * R * B⁻¹ =
          B⁻¹ + s • (B⁻¹ * C * R * B⁻¹) := by
      calc
        B⁻¹ + B⁻¹ * C * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * R * B⁻¹ =
            B⁻¹ + ((B⁻¹ * C) * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *
              R * B⁻¹ := by simp [Matrix.mul_assoc]
        _ = B⁻¹ + (s • ((B⁻¹ * C) * (1 : Matrix (Fin 1) (Fin 1) ℝ))) *
              R * B⁻¹ := by rw [Matrix.mul_smul]
        _ = B⁻¹ + (s • (B⁻¹ * C)) * R * B⁻¹ := by
              rw [Matrix.mul_one]
        _ = B⁻¹ + s • ((B⁻¹ * C) * R) * B⁻¹ := by
              rw [Matrix.smul_mul]
        _ = B⁻¹ + s • (((B⁻¹ * C) * R) * B⁻¹) := by
              rw [Matrix.smul_mul]
        _ = B⁻¹ + s • (B⁻¹ * C * R * B⁻¹) := by
              simp [Matrix.mul_assoc]
    have hTopRight :
        -(B⁻¹ * C * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
          s • (-(B⁻¹ * C)) := by
      calc
        -(B⁻¹ * C * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
            -(s • ((B⁻¹ * C) * (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
              rw [Matrix.mul_smul]
        _ = -(s • (B⁻¹ * C)) := by rw [Matrix.mul_one]
        _ = s • (-(B⁻¹ * C)) := by rw [← smul_neg]
    have hBottomLeft :
        -((s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * R * B⁻¹) =
          s • (-(R * B⁻¹)) := by
      calc
        -((s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * R * B⁻¹) =
            -((s • R) * B⁻¹) := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = -(s • (R * B⁻¹)) := by rw [Matrix.smul_mul]
        _ = s • (-(R * B⁻¹)) := by rw [← smul_neg]
    rw [hTopLeft, hTopRight, hBottomLeft]
  -- Substitute the normalized correction block and package it as a rank-one outer product.
  calc
    (bordered B b β)⁻¹ =
        Matrix.fromBlocks
          (B⁻¹ + s • (B⁻¹ * C * R * B⁻¹))
          (s • (-(B⁻¹ * C)))
          (s • (-(R * B⁻¹)))
          (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
            rw [hInv, hReshape]
    _ =
        Matrix.fromBlocks B⁻¹ 0 0 0 +
          s • Matrix.fromBlocks
            (B⁻¹ * C * R * B⁻¹)
            (-(B⁻¹ * C))
            (-(R * B⁻¹))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
              rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
              simp
    _ =
        Matrix.fromBlocks B⁻¹ 0 0 0 +
          s • Matrix.vecMulVec
            (borderedRankOneVector B b)
            (borderedRankOneVector B b) := by
              rw [bordered_rank_one_correction_eq B b hBsym]
    _ =
        Matrix.fromBlocks B⁻¹ 0 0 0 +
          (borderedSchurComplement B b β) ⁻¹ •
            Matrix.vecMulVec
              (borderedRankOneVector B b)
              (borderedRankOneVector B b) := by
                simp [s]

end

end Matrix
