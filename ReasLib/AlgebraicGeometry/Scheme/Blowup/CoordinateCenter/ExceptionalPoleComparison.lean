/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalTwist
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public section

/-!
# Exceptional twists and relative forms on coordinate blowups

This module re-exports the construction for blowing up the ideal generated
by coordinate variables, the sheaf machinery for exceptional twists, and
base change for exterior powers of relative differentials. These tools give
the setting for expressing bounds on poles of relative forms by twisting
along the exceptional divisor.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter

end AlgebraicGeometry.Blowup.CoordinateCenter
