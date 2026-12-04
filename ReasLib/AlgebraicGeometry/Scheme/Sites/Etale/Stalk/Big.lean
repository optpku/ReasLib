/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.Point.Universe
public import Mathlib.CategoryTheory.Sites.Point.Map

/-!
# Étale stalk and site-point imports

This module brings together geometric stalks on the small étale site and
relocalization from the small site to the big étale slice. It also re-exports
the general theory of points of sites and their maps.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

end AlgebraicGeometry.Scheme.GeometricPoint
