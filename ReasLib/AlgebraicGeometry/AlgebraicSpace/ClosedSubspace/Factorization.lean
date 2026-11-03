/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced

/-!
# Factorization through closed subspaces of algebraic spaces

A morphism from a reduced algebraic space factors through a closed immersion if and
only if the induced map on points lands in the image of that immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsClosedImmersion

end IsClosedImmersion

namespace ClosedSubspace

end ClosedSubspace

end AlgebraicGeometry.AlgebraicSpace
