/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.BaseChange
public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback

/-!
# Localized Chern classes and bivariant intersection

This module re-exports localized Chern classes and restriction of bivariant classes.
It brings together bivariant intersection, including the interpretation of a closed
immersion as a morphism over a base, with the pullback interfaces for derived Chern
classes and perfect complexes on ringed spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open ChernClass.Derived

end AlgebraicGeometry.LocalizedChern
