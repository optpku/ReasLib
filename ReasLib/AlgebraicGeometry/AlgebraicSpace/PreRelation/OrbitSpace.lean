/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SetTheoretic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SetTheoreticInvariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Orbit spaces of a pre-relation

A morphism of algebraic spaces over a base is an orbit space for a pre-relation when it
equalizes the two projections, separates geometric `R`-orbits, and is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

namespace IsOrbitSpace

end IsOrbitSpace

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
