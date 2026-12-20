/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure

/-!
# Pullback of Derived Modules with Quasicoherent Cohomology

This module defines derived pullback along arbitrary morphisms of schemes on the unbounded
derived categories of modules with quasicoherent cohomology. It also defines exact pullback
along an open immersion on the unbounded, bounded-below, bounded-above, and bounded categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace pullback

end pullback

/-- The bounded-below derived category `D⁺_QCoh(𝒪_X)`. -/
abbrev Plus (X : Scheme.{u}) :=
  DerivedCategory.Plus.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- The bounded-above derived category `D⁻_QCoh(𝒪_X)`. -/
abbrev Minus (X : Scheme.{u}) :=
  DerivedCategory.Minus.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- The bounded derived category `Dᵇ_QCoh(𝒪_X)`. -/
abbrev Bounded (X : Scheme.{u}) :=
  DerivedCategory.Bounded.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

namespace OpenImmersion

end OpenImmersion

end AlgebraicGeometry.Scheme.DerivedQCoh
