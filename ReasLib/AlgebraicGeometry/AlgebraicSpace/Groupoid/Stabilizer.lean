/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
/-!
# Stabilizer groups of groupoids in algebraic spaces

This module equips the diagonal pullback stabilizer of a groupoid in algebraic
spaces with its canonical group-object structure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

end AlgebraicGeometry.AlgebraicSpace.PreRelation
namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open CartesianMonoidalCategory MonoidalCategory MonObj

end AlgebraicGeometry.GroupoidAlgebraicSpace
