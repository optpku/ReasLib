/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.InfinitesimalNeighbourhood

/-!
# Factorization through infinitesimal neighbourhoods

This module re-exports infinitesimal neighbourhoods of immersions and the
lift through a closed subscheme when its defining ideal sheaf is contained
in the kernel of the morphism. For the `n`th neighbourhood in the canonical
open coborder, the defining ideal sheaf is the `(n + 1)`st power of the
ideal sheaf of the closed factor of the immersion.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood
