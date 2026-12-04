/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace

/-!
# Trace imports for normalized dualizing complexes

This module re-exports the imports for studying trace maps through right
adjoints to derived quasicoherent pushforward. The exports bring together
relative dualizing complexes, Brown representability, and the projection
formula and monoidal structure used in sheaf-level trace constructions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction
open Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {S : Scheme.{u}} [hS : IsNoetherian S]
variable {X Y : Scheme.FiniteTypeOver S} (f : X ⟶ Y) [hProper : IsProper f.hom.left]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
  [HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)]

variable (ωS : RingedSpace.ModuleDerived S.toRingedSpace)
  
variable (ωX : DerivedQCoh X.obj.left) (ωY : DerivedQCoh Y.obj.left)

end AlgebraicGeometry.Scheme.DerivedQCoh
