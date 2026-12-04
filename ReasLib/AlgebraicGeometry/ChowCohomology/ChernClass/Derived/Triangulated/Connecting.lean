/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated

/-!
# Triangles and derived Chow Chern classes

This module re-exports the triangulated setting for derived Chow Chern classes,
including envelope descent for Chern classes of perfect complexes, distinguished
triangles of derived modules, and completed integral Chow cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated
open AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism

universe u

namespace AlgebraicGeometry.ChernClass.Derived

variable {X : Scheme.{u}} [noetherian : IsLocallyNoetherian X]
variable (T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace))
variable (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))

end AlgebraicGeometry.ChernClass.Derived
