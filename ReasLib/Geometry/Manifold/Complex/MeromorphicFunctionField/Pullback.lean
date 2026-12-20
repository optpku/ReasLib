/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Congruence.Hom
public import ReasLib.Geometry.Manifold.Complex.CompactRiemannSurface
public import ReasLib.Geometry.Manifold.Complex.MeromorphicFunctionField

/-!
# Pullback of meromorphic functions

Nonconstant holomorphic maps pull meromorphic functions back by composition. The quotient map
below descends composition of representatives through codiscrete equality, so values assigned
at poles do not affect pullback.
-/

@[expose] public section

open scoped Manifold MeromorphicFunctionField Topology
open CategoryTheory

noncomputable section

universe u

-- Match the normed-group and scalar structures used by the meromorphic-field owner.
-- They normalize mathlib's inherited complex instances in chart expressions.
noncomputable local instance : NormedAddCommGroup ℂ :=
  NonUnitalNormedRing.toNormedAddCommGroup

noncomputable local instance : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace ℂ

namespace MeromorphicFunctionField

variable {X Y Z : CompactRiemannSurface.{u}}

end MeromorphicFunctionField
