/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat

/-!
# Scheme modules, fibers, and relative flatness

This module re-exports the theory of scheme fibers, sober spaces and relative
flatness of sheaves of modules. Scheme fibers describe the source over a point
of the base, while sobriety supplies generic points for irreducible closed subsets.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace flatOverInCodimensionZero

end flatOverInCodimensionZero

end AlgebraicGeometry.Scheme.Modules
