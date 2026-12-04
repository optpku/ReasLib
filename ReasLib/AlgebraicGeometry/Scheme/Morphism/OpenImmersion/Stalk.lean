/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpreadingOut
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Spreading out and finite type for scheme morphisms

This module reexports spreading-out results relating morphisms on open neighborhoods
to maps on stalks. It also reexports the pointwise affine-neighborhood condition for
finite type and the finite-type property for scheme morphisms, which combines local
finite type with quasi-compactness.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

end Scheme.Hom
end AlgebraicGeometry
