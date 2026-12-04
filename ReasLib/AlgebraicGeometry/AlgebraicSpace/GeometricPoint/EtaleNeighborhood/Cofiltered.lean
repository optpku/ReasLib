/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Étale neighborhoods and cofiltered categories

This module reexports the category of étale neighborhoods of a geometric point.
Its objects are étale maps to the algebraic space equipped with a chosen lift
of the point. It also reexports representability of algebraic spaces by schemes
and the categorical definitions and lemmas for filtered and cofiltered categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
  (xbar : AlgebraicGeometry.AlgebraicSpace.GeometricPoint X)

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
