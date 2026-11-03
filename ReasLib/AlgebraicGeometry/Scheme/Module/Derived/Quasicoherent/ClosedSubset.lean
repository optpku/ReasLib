/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedSubset
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Quasi-coherence of the underlying ambient derived module of a supported object. -/
def quasiCoherentOnSupport (X : Scheme.{u}) (T : TopologicalSpace.Closeds X) :
    ObjectProperty
      (SheafOfModules.ClosedSubset.SupportedDerived X.toRingedSpace.ringCatSheaf T) :=
  (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).inverseImage
    (SheafOfModules.ClosedSubset.SupportedDerived.inclusion X.toRingedSpace.ringCatSheaf T)

/-- The category of derived `𝒪_X`-modules with quasi-coherent cohomology supported on `T`. -/
abbrev SupportedOn (X : Scheme.{u}) (T : TopologicalSpace.Closeds X) :=
  (quasiCoherentOnSupport X T).FullSubcategory

namespace SupportedOn

end SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh

end
