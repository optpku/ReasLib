/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Biproducts and finite local rank of scheme modules

This module reexports finite biproducts in the category of module sheaves
on a scheme, where the finite direct sum also serves as the finite product.
It also reexports the predicates for finite local freeness and for finite
local freeness of a specified rank on the opens site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
