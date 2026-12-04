/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# Morphisms of étale neighbourhoods

This module re-exports the category of étale neighbourhoods of a point and its
elementary full subcategory. The imported morphism API expresses a refinement
as a morphism over the base taking the chosen point of the refining neighbourhood
to the chosen point of the target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

end AlgebraicGeometry.Scheme.EtaleNeighborhood
