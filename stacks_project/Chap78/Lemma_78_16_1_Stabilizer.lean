/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Stabilizer

/-!
# Stabilizer groups of groupoids in algebraic spaces

This module retains typed compatibility checks for the reusable stabilizer API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

end AlgebraicGeometry.AlgebraicSpace.PreRelation

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open CartesianMonoidalCategory MonoidalCategory MonObj

end AlgebraicGeometry.GroupoidAlgebraicSpace
