/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement

/-!
# Open complement maps for algebraic spaces

This module re-exports the inverse-image and open-subspace constructions used
for open complements. In the pullback describing the inverse image of an open
complement, the second projection maps that inverse image to the complement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace openComplementAlong

end openComplementAlong

end AlgebraicGeometry.AlgebraicSpace

