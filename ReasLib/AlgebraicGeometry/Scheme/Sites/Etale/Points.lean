/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.CategoryTheory.Sites.Topos.Point.TypeImage

/-!
# Geometric points of the small étale site

This module reexports the site point associated to a geometric point of a
scheme and the stalk formed as a colimit over pointed étale neighborhoods.
It also exports the type-valued inverse image of a topos point and its
adjunction with direct image from types to sheaves.
-/

open CategoryTheory AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale
