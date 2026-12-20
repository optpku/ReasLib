/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedSubset
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Derived modules with quasi-coherent cohomology supported on a closed subset

For a scheme `X` and a closed subset `T`, `DerivedQCoh.SupportedOn X T` is the full
subcategory of derived modules supported on `T` whose cohomology sheaves are quasi-coherent.
The defining property `quasiCoherentOnSupport` tests quasi-coherence after applying the
inclusion into the ambient derived category of `𝒪_X`-modules.
-/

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
