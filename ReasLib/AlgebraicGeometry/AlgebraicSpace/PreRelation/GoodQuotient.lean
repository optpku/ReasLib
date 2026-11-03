/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Topological
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.InvariantFunctions

/-!
# Good quotients of a pre-relation

A good quotient is invariant, affine, and surjective. After every target base change,
it maps invariant closed subsets to closed subsets and preserves their binary
intersections. Its target structure sheaf is canonically the sheaf of invariant functions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

end AlgebraicGeometry.AlgebraicSpace.PreRelation
