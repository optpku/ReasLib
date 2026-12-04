/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Neighborhood

/-!
# Imports for sections over finite étale neighborhoods

This module re-exports the open subschemes around the support of an ideal sheaf
on a Noetherian scheme and their inclusions into the ambient scheme. The index
for these neighborhoods orders the opens by inclusion and treats the closed
subscheme cut out by the ideal as a bottom element.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtaleNeighborhood

end AlgebraicGeometry.Scheme.FiniteEtaleNeighborhood
