/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Recursive
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Details

/-!
# QR Driver

This file assembles the active QR framework driver from concrete target and
base-case data, using a QR-specific head-tail submatrix strategy core together
with QR-specific proof hooks.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

section GenericTarget

variable {R : Type*} [Semiring R]

/-- The square-universe predicate that the underlying matrix admits a QR factorization. -/
def QR_P (x : SquareUniverse R) : Prop :=
  HasQR x.A

/-- The QR factorization predicate restricted to square matrices of positive dimension. -/
def QR_P_sub (x_sub : PosSquareUniverse R) : Prop :=
  QR_P (x_sub : SquareUniverse R)

/-- On the positive square subtype, the QR predicate agrees with the ambient predicate. -/
@[simp] theorem qr_P_compat (x_sub : PosSquareUniverse R) :
    QR_P_sub x_sub ↔ QR_P (x_sub : SquareUniverse R) :=
  Iff.rfl

/-- A square-universe matrix admits a QR factorization if it lies outside the image of the
positive square subtype or its dimension is at most the base measure (zero). Either condition
forces its dimension to be zero. -/
theorem qr_base_univ (x : SquareUniverse R) :
    ((∀ (x_sub : PosSquareUniverse R), (x_sub : SquareUniverse R) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      QR_P x := by
  intro hx
  exact base_qr_zero_dim_sq
    (squareSubtypeBaseDimEqZero x hx)

end GenericTarget

/-- The real head-tail QR strategy transports QR through its orthogonal reduction and lifts a
QR factorization of the trailing principal submatrix to a QR-ready matrix. -/
noncomputable def qr_strategy_proof :
    SquareStrategyProofData ℝ QR_P qrHeadTailSubmatrixStrategyCore where
  transport := by
    intro ι fι dι oι nι A B hBA hP
    rcases hBA with rfl | ⟨t, rfl⟩
    · exact hP
    · exact qr_transport_of_orthogonal_left_of_transpose t.1 A t.2.1 t.2.2 hP
  lift := by
    intro ι fι dι oι nι A hA hP
    exact qrReady_headTailSubmatrixLift A hA hP

/-- The real head-tail QR strategy bundled with its transport and lifting laws. -/
noncomputable def qr_strategy_data : SquareStrategyData ℝ QR_P :=
  mkSquareStrategyData qrHeadTailSubmatrixStrategyCore qr_strategy_proof

/-- The real QR induction driver assembled from the zero-dimensional base case and the
head-tail submatrix strategy with its transport and lifting laws. -/
noncomputable def qr_framework_inst : SquareSubtypeInductionInstance ℝ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    QR_P
    qr_base_univ
    qr_strategy_data

/-- Every real square matrix with a finite linearly ordered index type and decidable equality
factors as an orthogonal matrix times an upper triangular matrix. -/
theorem exists_qr_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : HasQR A :=
  SquareSubtypeInductionInstance.prove_for_matrix (inst := qr_framework_inst) A

end MatDecompFormal.Instances
