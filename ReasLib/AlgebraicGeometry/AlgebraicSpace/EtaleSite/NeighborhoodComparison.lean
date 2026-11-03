/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion

public import Mathlib.CategoryTheory.Elements
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Neighborhood

/-!
# Comparison of small étale neighborhoods with étale neighborhoods of algebraic spaces

Scheme étale neighborhoods of a geometric point are the objects of `smallEtaleSite X` with a
chosen lift. The chart functor `smallEtaleToSpaces` sends their underlying schemes to represented
algebraic spaces, giving étale neighborhoods in `spacesEtaleSite X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
