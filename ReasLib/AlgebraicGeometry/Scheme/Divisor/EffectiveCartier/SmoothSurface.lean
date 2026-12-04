/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Effective Cartier divisors on smooth surfaces

This module brings together effective Cartier divisors, presented as closed
immersions with invertible ideal sheaf, and the category of schemes over a
field. It also re-exports the tools for smooth morphisms and topological Krull
dimension used to describe smooth surfaces.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

end AlgebraicGeometry.Scheme.IdealSheafData
