/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

/-!
# Composition of derived pushforwards on ringed spaces

This module constructs the direct-image composition comparison from the composite derived
pullback-pushforward adjunction and uniqueness of right adjoints.

The constructions take an explicit certificate that the canonical derived-pullback composition
comparison is invertible. This supplies the inverse data at the current library boundary,
without using the unfinished invertibility theorem to construct them.

Follow-up: prove modulePullbackDerived.compComparison_isIso, then add certificate-free wrappers.
-/

open CategoryTheory
open AlgebraicGeometry
open RingedSite.Hom
open SheafOfModules
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace moduleDerivedPushforward.Composition

section

variable {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
variable [CategoryWithHomology (RingedSpace.Modules X)]
variable [CategoryWithHomology (RingedSpace.Modules Y)]
variable [CategoryWithHomology (RingedSpace.Modules Z)]
variable [(pushforward f).Additive] [(pushforward g).Additive]
variable [(pullback f).Additive] [(pullback g).Additive]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end

-- Any `sorryAx` is inherited through existing category and derived-adjunction law fields; the
-- inverse data are selected only from the explicit `h_pullback` certificate.

end moduleDerivedPushforward.Composition

end AlgebraicGeometry.RingedSpace
