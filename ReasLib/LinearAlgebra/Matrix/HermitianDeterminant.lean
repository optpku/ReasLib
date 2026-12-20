/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-!
# Shifted determinants of two-by-two Hermitian matrices

For a complex Hermitian two-by-two matrix with diagonal entries `d * A`
and `d * B` and upper off-diagonal entry `d * C`, the lower off-diagonal
entry is the conjugate of `d * C`. When `d` is real, subtracting `d * κ`
times the identity gives determinant `d² ((A - κ) (B - κ) - C * star C)`.
-/

public section

namespace Matrix.IsHermitian

/-- For a complex Hermitian two-by-two matrix with diagonal entries `d * A` and
`d * B` and upper off-diagonal entry `d * C`, shifting by `d * κ` times the identity
factors the determinant into `d ^ 2` times the shifted residual determinant. -/
theorem det_sub_smul_one_of_entries {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Q.IsHermitian) (d κ : ℝ) (A B C : ℂ)
    (h00 : Q 0 0 = (d : ℂ) * A) (h11 : Q 1 1 = (d : ℂ) * B)
    (h01 : Q 0 1 = (d : ℂ) * C) :
    Matrix.det (Q - ((d * κ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (d : ℂ) ^ 2 * ((A - (κ : ℂ)) * (B - (κ : ℂ)) - C * star C) := by
  have h10 : Q 1 0 = star (Q 0 1) := (hQ.apply 1 0).symm
  simp [Matrix.det_fin_two, h00, h11, h01, h10, Complex.star_def]
  ring

end Matrix.IsHermitian
