/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf
open localCohomology
open scoped ModuleCat

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

#check (idealOnOpen :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (S : AffineAlgebraizationSetup A), S.U.toScheme.IdealSheafData)

#check (OpenNeighborhoods :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (S : AffineAlgebraizationSetup A), Type u)

#check (neighborhoodSectionsDiagram :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (S : AffineAlgebraizationSetup A) (M : S.U.toScheme.Modules),
    (OpenNeighborhoods S)ᵒᵖ ⥤ Type u)

end AlgebraicGeometry.AffineAlgebraizationSetup
