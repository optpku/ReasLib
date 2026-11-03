/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Map

/-!
# The isomorphism functor of a module morphism, as a functor of points over `S`

For a morphism of quasi-coherent modules on an algebraic space over `B`, the
isomorphism subfunctor of `B.functorOfPoints` records the morphisms from schemes
over `S` to `B` along which the module morphism becomes invertible.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

namespace isomorphismOverSFunctor

end isomorphismOverSFunctor

end AlgebraicGeometry.AlgebraicSpace.Modules
