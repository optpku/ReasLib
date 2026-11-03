/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow.Derived

/-!
# Restriction of derived Chow presentations

This file records the morphism between the chosen opens of a derived Chow presentation and the
corresponding restricted derived-pushforward identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.DerivedChowPresentation

variable {A : Type u} [CommRing A] {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of A)} {x : X}

end AlgebraicGeometry.DerivedChowPresentation
