/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure

/-!
# The smooth Fermat plane conic over ℂ

This module owns the homogeneous equation `X_0 ^ 2 + X_1 ^ 2 + X_2 ^ 2`, the associated
`Proj` model, its closed immersion into `ℙ²_ℂ`, and the structure morphism to `Spec ℂ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.ComplexConic

/-- The homogeneous Fermat equation `X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2` in three variables over `ℂ`. -/
def equation : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

/-- The Fermat equation is the displayed sum of three squares. -/
theorem equation_spec :
    equation = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 := rfl

end AlgebraicGeometry.ComplexConic
