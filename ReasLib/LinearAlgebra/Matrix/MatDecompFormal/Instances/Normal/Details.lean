/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.Analysis.Matrix.HermitianParts
import ReasLib.LinearAlgebra.Matrix.Normal
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Normal Matrix Decomposition Details

The square-universe predicates express the normal-matrix spectral target for
induction. Simultaneous reindexing preserves the diagonal condition on the
decomposition witness.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/--
A square-universe element satisfies this predicate if normality of its matrix implies
unitary diagonalizability. The implication is vacuously true for a non-normal matrix.
-/
def NormalSpectral_P (x : SquareUniverse ℂ) : Prop :=
  IsNormalMatrix x.A → HasNormalSpectral x.A

/-- The normal spectral predicate restricted to the positive square universe. -/
def NormalSpectral_P_sub (x_sub : PosSquareUniverse ℂ) : Prop :=
  NormalSpectral_P (x_sub : SquareUniverse ℂ)

/-- The positive-size predicate agrees with the square-universe predicate under coercion. -/
@[simp] theorem normalSpectral_P_compat (x_sub : PosSquareUniverse ℂ) :
    NormalSpectral_P_sub x_sub ↔ NormalSpectral_P (x_sub : SquareUniverse ℂ) :=
  Iff.rfl

/-- Simultaneously reindexing the rows and columns of a diagonal matrix preserves diagonality. -/
lemma isDiag_reindex
    {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R]
    (e : α ≃ β) {D : Matrix α α R} (hD : D.IsDiag) :
    (Matrix.reindex e e D).IsDiag :=
  hD.submatrix e.symm.injective

end MatDecompFormal.Instances
