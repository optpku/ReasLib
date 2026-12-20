/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Units and inverses of dependent block-diagonal matrices

A dependent block-diagonal matrix is a unit if each diagonal block is a unit.
In that case its nonsingular inverse is obtained by inverting each block.
-/

public section

namespace Matrix

variable {R α : Type*} {β : α → Type*}
variable [Fintype α] [DecidableEq α] [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]

/-- A dependent block-diagonal matrix with unit diagonal blocks is a unit. -/
theorem isUnit_blockDiagonal' [Semiring R] {P : ∀ a, Matrix (β a) (β a) R}
    (hP : ∀ a, IsUnit (P a)) : IsUnit (blockDiagonal' P) :=
  (Pi.isUnit_iff.mpr hP).map (blockDiagonal'RingHom β R)

/-- The nonsingular inverse of a dependent block-diagonal matrix with unit blocks
is the block-diagonal matrix of the nonsingular inverses of those blocks. -/
theorem inv_blockDiagonal' [CommRing R] {P : ∀ a, Matrix (β a) (β a) R}
    (hP : ∀ a, IsUnit (P a)) :
    (blockDiagonal' P)⁻¹ = blockDiagonal' (fun a => (P a)⁻¹) := by
  apply inv_eq_right_inv
  rw [← blockDiagonal'_mul]
  have h : (fun a => P a * (P a)⁻¹) = (1 : ∀ a, Matrix (β a) (β a) R) := by
    funext a
    exact mul_nonsing_inv (P a) ((isUnit_iff_isUnit_det (P a)).mp (hP a))
  rw [h, blockDiagonal'_one]

end Matrix
