/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.InseparableCubic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Example 53.13.6 (1): the explicit nonsingular projective cubic has genus one. -/

/- Example 53.13.6 (2): the standard projective line has genus zero. -/

/- Example 53.13.6 (3): the constructed projection induces a degree-three extension. -/

/- Example 53.13.6 (4): the induced function-field extension is purely inseparable. -/

/- Example 53.13.6 (5): the constructed cubic is an integral curve over the field. -/

/- Example 53.13.6 (6): the cubic is nonsingular in the sense of regularity. -/

/- Example 53.13.6 (7): the constructed closed immersion exhibits projectivity. -/

/- Example 53.13.6 (8): the cubic is proper over the field. -/

/- Example 53.13.6 (9): the chart containing `(0 : 1 : 0)` is smooth over the field. -/

/- Example 53.13.6 (10): the zeroth affine chart has equation `x² - y³ + a`. -/
@[stacks 0CD1] #check (AlgebraicGeometry.InseparableCubic.equation_dehomogenizeAt_zero :
  ∀ {k : Type u} [Field k] (a : k),
    ProjectiveSpace.dehomogenizeAt 2 0 (Equiv.refl (Fin 2)) (InseparableCubic.equation a) =
      MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.X (1 : Fin 2) ^ 3 + MvPolynomial.C a)

/- Example 53.13.6 (11): the projection is a morphism over the coefficient field. -/

/- Example 53.13.6 (12): the projection's affine domain is the zeroth cubic chart. -/

/- Example 53.13.6 (13): the projection on the affine chart sends `(x, y)` to `x`. -/

/- Example 53.13.6 (14): the projection is dominant. -/

