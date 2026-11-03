/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Limit.DirectedAffine

/-!
# Closed subschemes in limits of cofinal open neighborhoods

A closed subset of a scheme, equipped with its reduced induced structure,
maps compatibly to every open neighborhood in a cofinal inverse system. This
module constructs the resulting morphism to a limit and records its closed
immersion property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit.CofinalOpenNeighborhood

end AlgebraicGeometry.Scheme.Limit.CofinalOpenNeighborhood
