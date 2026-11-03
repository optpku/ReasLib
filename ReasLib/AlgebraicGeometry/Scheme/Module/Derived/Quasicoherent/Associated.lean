/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

/-!
# Associated modules in the derived quasicoherent category

This file places an associated module sheaf in degree zero as an object of the derived category
with quasicoherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.Module.Associated

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DerivedQCoh.Associated

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

end Scheme.DerivedQCoh.Associated
end AlgebraicGeometry
