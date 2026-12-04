/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom

/-!
# Local complete intersections and locality on the source

This module brings together the pointwise affine-neighborhood formulation of
scheme morphism properties and the presentation-theoretic local complete
intersection condition on ring homomorphisms. It also re-exports the big
syntomic site of schemes and the categorical framework for local morphism
properties.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyOfType

end AlgebraicGeometry.LocallyOfType
