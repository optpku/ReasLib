/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.PushforwardStructure
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Module.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Exact

/-!
# Derived modules over a pushed-forward structure sheaf

This file defines the derived category with quasicoherent cohomology over a pushed-forward
structure sheaf and the restriction-of-scalars functor to the base scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X S : Scheme.{u}}

/-- The full subcategory of derived modules over `f_*𝒪_X` whose cohomology sheaves are
quasicoherent. -/
abbrev PushforwardQCoh (f : X ⟶ S) :=
  DerivedCategory.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty
      (RingedSpace.Hom.PushforwardStructure.target f.toShHom))

namespace pushforwardQCohRestrictionDerived

end pushforwardQCohRestrictionDerived

namespace pushforwardQCohRestriction

end pushforwardQCohRestriction

end AlgebraicGeometry.Scheme.DerivedQCoh
