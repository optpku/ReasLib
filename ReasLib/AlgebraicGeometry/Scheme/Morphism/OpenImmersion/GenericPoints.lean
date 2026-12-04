/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Topology.Sober

/-!
# Open immersions and generic points

This module re-exports open immersions and separated morphisms of schemes
alongside the topology of sober spaces. The latter includes generic points
of irreducible components and the characterization of a generic point by
the closure of its singleton.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.IsOpenImmersion

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

end AlgebraicGeometry.IsOpenImmersion
