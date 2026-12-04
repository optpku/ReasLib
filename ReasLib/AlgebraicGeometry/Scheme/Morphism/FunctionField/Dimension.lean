/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Function-field degrees and relative dimension functions

This module re-exports the degree of a morphism of integral schemes, computed
as the dimension of the source function field over the target function field
when a finite field extension is supplied. It also re-exports the relative
dimension function for a locally finite type morphism, which adds the
residue-field transcendence degree at each source point to the value of the
target dimension function at its image.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
