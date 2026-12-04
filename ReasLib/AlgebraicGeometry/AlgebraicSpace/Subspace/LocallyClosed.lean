/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace

/-!
# Locally closed subspaces of algebraic spaces

This module re-exports the definitions of open, closed, and locally closed subspaces.
A subspace of an algebraic space consists of another algebraic space over the same base,
together with a morphism to the original space. The morphism is an open immersion for an open
subspace, a closed immersion for a closed subspace, and an immersion for a locally closed subspace.
Each kind of subspace can be constructed from a morphism equipped with the corresponding
immersion property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OpenSubspace

end AlgebraicGeometry.AlgebraicSpace.OpenSubspace

namespace AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

end AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

