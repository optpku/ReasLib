/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Dense open subschemes and the étale cohomology of curves

This module re-exports open immersions and the étale-site imports for extension
by zero, which is used to regard coefficients on an open subscheme as
coefficients on the ambient curve. It also exports predicates for vanishing
and finiteness of global étale cohomology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

end AlgebraicGeometry.Scheme.Etale.CurveCohomology
