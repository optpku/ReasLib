/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.ZMod
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Constant coefficients for étale extension by zero

This module re-exports the small étale sheaf constructions for extension by
zero together with the affine étale site and constant abelian sheaves with
coefficients in the integers modulo a natural number.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Etale.TorsionOnCurve

end AlgebraicGeometry.Etale.TorsionOnCurve
