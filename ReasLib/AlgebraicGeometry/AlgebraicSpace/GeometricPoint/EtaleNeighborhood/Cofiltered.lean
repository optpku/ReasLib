/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import Mathlib.CategoryTheory.Filtered.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
  (xbar : AlgebraicGeometry.AlgebraicSpace.GeometricPoint X)

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
