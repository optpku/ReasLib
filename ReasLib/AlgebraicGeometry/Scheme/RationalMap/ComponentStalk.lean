/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RationalMap.Over
public import Mathlib.Algebra.Category.Ring.FinitePresentation

/-!
# Rational maps on the stalks of irreducible components

This file evaluates a rational map on the local spectra at the generic points
of the irreducible components of its source.
-/

@[expose] public section

open CategoryTheory hiding Quotient
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- Families of maps from the local spectra at the generic points of the irreducible
components of `X` to `Y` that commute with the structure maps to `S`. -/
abbrev ComponentStalkMaps (S X Y : Scheme.{u}) [X.Over S] [Y.Over S] :=
  ∀ Z : irreducibleComponents X,
    { g : Spec (X.presheaf.stalk (genericPoints.ofComponent Z)) ⟶ Y //
      g ≫ Y ↘ S = X.fromSpecStalk (genericPoints.ofComponent Z) ≫ X ↘ S }

/-- Component stalk maps are precisely component-indexed morphisms from the generic local
spectra that commute with the maps to the base scheme. -/
theorem componentStalkMaps_def (S X Y : Scheme.{u}) [X.Over S] [Y.Over S] :
    ComponentStalkMaps S X Y =
      (∀ Z : irreducibleComponents X,
        { g : Spec (X.presheaf.stalk (genericPoints.ofComponent Z)) ⟶ Y //
          g ≫ Y ↘ S = X.fromSpecStalk (genericPoints.ofComponent Z) ≫ X ↘ S }) :=
  rfl

namespace PartialMap

end PartialMap

namespace RationalMap

end RationalMap

end AlgebraicGeometry.Scheme
