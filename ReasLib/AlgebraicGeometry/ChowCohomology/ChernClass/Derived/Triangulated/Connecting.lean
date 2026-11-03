/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated
open AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism

universe u

namespace AlgebraicGeometry.ChernClass.Derived

variable {X : Scheme.{u}} [noetherian : IsLocallyNoetherian X]
variable (T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace))
variable (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))

end AlgebraicGeometry.ChernClass.Derived
