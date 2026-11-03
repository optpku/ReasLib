/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite

@[expose] public section

/-!
# Derived pullback-pushforward adjunctions on ringed spaces

The unit and counit use the specified cell and K-injective augmentations and the
ordinary cochain adjunction. Native localization descends these maps. The
absolute-derived pair is retained only as a compatibility input of the legacy
wrapper; it supplies no data to the construction.
-/

open AlgebraicGeometry CategoryTheory ComplexShape
open AlgebraicGeometry.RingedSpace.Hom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section
universe u
namespace AlgebraicGeometry.RingedSpace

namespace DerivedAdjunction

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

end DerivedAdjunction

section Compatibility
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
variable [CategoryWithHomology (RingedSpace.Modules X)]
variable [CategoryWithHomology (RingedSpace.Modules Y)]
variable [(pushforward f).Additive] [(pullback f).Additive]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived f) (ModuleQis Y)]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end Compatibility

end AlgebraicGeometry.RingedSpace
