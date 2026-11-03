/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder

/-!
# Infinitesimal deformations of algebraic spaces

For a morphism of first-order thickenings of algebraic spaces whose map on the
closed subspaces is flat, flatness of the ambient map together with cartesianness
is equivalent to the canonical conormal comparison being an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening

end AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening
