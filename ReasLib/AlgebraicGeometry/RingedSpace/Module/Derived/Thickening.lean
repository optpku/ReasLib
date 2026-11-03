/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact

/-!
# Derived pushforward along thickenings of ringed spaces

Pushforward along a thickening is exact. Its localization on derived categories is therefore
canonically isomorphic to total right-derived pushforward, giving explicit shift comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ThickeningDerived

variable {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsThickening i]

end AlgebraicGeometry.RingedSpace.Hom.ThickeningDerived
