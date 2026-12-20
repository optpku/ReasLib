/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Details
import ReasLib.LinearAlgebra.Matrix.SingularValueDecomposition

/-!
# Singular Value Decomposition Details

The rectangular descent predicates apply singular value decomposition to the
matrix of a rectangular universe element. The block criterion combines a scalar
head with an SVD on the remaining rows and columns.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- Universe-level SVD predicate used by the rectangular subtype induction framework. -/
def SVD_P (x : RectUniverse ℂ) : Prop :=
  HasSVD x.A

/-- The SVD predicate restricted to matrices with positive row and column cardinalities. -/
def SVD_P_sub (x_sub : PosRectUniverse ℂ) : Prop :=
  SVD_P (x_sub : RectUniverse ℂ)

/-- The positive-size SVD predicate agrees with the rectangular predicate under coercion. -/
@[simp] theorem svd_P_compat (x_sub : PosRectUniverse ℂ) :
    SVD_P_sub x_sub ↔ SVD_P (x_sub : RectUniverse ℂ) :=
  Iff.rfl

section BlockLift

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix with a nonnegative scalar head, zero mixed blocks, and an SVD in
the tail block has an SVD. -/
theorem svd_of_blockReady_reindex
    (A : Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (h₁₁ : A.toBlocks₁₁ = (fun _ _ : Unit => (σ : ℂ)))
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0)
    (hTail : HasSVD A.toBlocks₂₂) :
    HasSVD A := by
  have hA :
      A =
        fromBlocks (fun _ _ : Unit => (σ : ℂ)) 0 0 A.toBlocks₂₂ := by
    exact (Matrix.ext_iff_blocks).2 ⟨h₁₁, h₁₂, h₂₁, rfl⟩
  rw [hA]
  exact svd_blockDiag_unit σ hσ hTail

end BlockLift

end MatDecompFormal.Instances
