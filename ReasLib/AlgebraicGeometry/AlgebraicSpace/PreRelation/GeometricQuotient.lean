/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Submersive
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.OrbitSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.InvariantFunctions

/-!
# Geometric quotients of a pre-relation

A morphism of algebraic spaces over a base is a geometric quotient of a pre-relation when it is
an orbit space, is universally submersive, and identifies functions on the quotient with
`R`-invariant functions on the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

namespace IsGeometricQuotient

end IsGeometricQuotient

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
