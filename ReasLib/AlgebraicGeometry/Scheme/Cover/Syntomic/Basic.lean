/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic

/-!
# Syntomic covers of schemes

This module provides the canonical bundled presentation of a syntomic cover.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry

/-- A syntomic covering of `T` represented as a canonical fixed-target
`Scheme.Cover`. -/
@[stacks 0225]
abbrev SyntomicCover (T : Scheme.{u}) :=
  T.Cover (Scheme.precoverage (@Syntomic))

end AlgebraicGeometry
