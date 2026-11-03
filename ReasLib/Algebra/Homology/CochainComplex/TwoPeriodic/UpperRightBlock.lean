/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ModuleEnd
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Two-periodic complexes from invertible upper-right matrix blocks

This file constructs an exact two-periodic complex from two invertible matrices placed in
the upper-right blocks of square-zero endomorphisms and states its determinant formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.TwoPeriodicEndomorphism.UpperRightBlock

variable {k : Type u} [Field k]

/-- The endomorphism whose matrix has `U` as its upper-right block and zero in
the other three blocks. -/
def endomorphism {a : ℕ} (U : Matrix.GeneralLinearGroup (Fin a) k) :
    Module.End k (Fin a ⊕ Fin a → k) :=
  Matrix.toLin' (Matrix.fromBlocks 0 U 0 0)

end CategoryTheory.TwoPeriodicEndomorphism.UpperRightBlock
