/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Closed immersions of schemes over a base

Given a closed immersion into a scheme over a base, the source becomes a scheme
over that base by composing with the target's structure morphism. The instance
`overHomMkIsClosedImmersion` identifies the underlying scheme map of the
resulting morphism over the base as a closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- The underlying morphism of the canonical map to an over-scheme is a closed
immersion whenever the given scheme morphism is a closed immersion. -/
instance overHomMkIsClosedImmersion
    {S : Scheme.{u}} {X : Over S} {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i] :
    IsClosedImmersion (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X).left :=
  ‹IsClosedImmersion i›

end AlgebraicGeometry.Scheme
