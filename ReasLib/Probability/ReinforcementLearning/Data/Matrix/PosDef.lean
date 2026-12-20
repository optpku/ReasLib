/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real

import ReasLib.LinearAlgebra.Matrix.PosDef.Nonsymmetric
import ReasLib.LinearAlgebra.Matrix.MulVec

/-!
# Invertibility from definite matrix quadratic forms

The definiteness criteria for real matrices and their symmetrizations give canonical inverses
for the matrix and its determinant when the quadratic form has either strict sign.
-/

namespace Matrix

variable {α : Type*} [Fintype α] (A : Matrix α α ℝ)
variable [DecidableEq α]

/-- The determinant of a real matrix with a strictly positive quadratic form is invertible. -/
noncomputable instance instInvertibleRealDetOfPosDefAsymm [h : PosDefAsymm A] : Invertible A.det :=
  invertibleOfNonzero ((A.isUnit_iff_isUnit_det.mp h.isUnit).ne_zero)

/-- A real matrix with a strictly positive quadratic form is invertible. -/
noncomputable instance instInvertibleRealOfPosDefAsymm [PosDefAsymm A] : Invertible A :=
  Matrix.invertibleOfDetInvertible A

/-- The determinant of a real matrix with a strictly negative quadratic form is invertible. -/
noncomputable instance instInvertibleRealDetOfNegDefAsymm [h : NegDefAsymm A] : Invertible A.det :=
  invertibleOfNonzero ((A.isUnit_iff_isUnit_det.mp h.isUnit).ne_zero)

/-- A real matrix with a strictly negative quadratic form is invertible. -/
noncomputable instance instInvertibleRealOfNegDefAsymm [NegDefAsymm A] : Invertible A :=
  Matrix.invertibleOfDetInvertible A

end Matrix
