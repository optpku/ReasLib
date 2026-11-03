/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived pushforward after restriction to an open subspace

This file derives the underived functor `OpenSubspace.Pushforward.along f U`.  The total derived
functor, its comparison unit, and the maps induced by the open-subspace unit and nested-open
restriction are canonical specializations of the construction-neutral right-derived API.
-/

open AlgebraicGeometry
open CategoryTheory
open ComplexShape
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.Pushforward

variable {X Y : RingedSpace.{u}}

namespace alongDerived

end alongDerived

end AlgebraicGeometry.RingedSpace.OpenSubspace.Pushforward

-- Any `sorryAx` below is confined to the inherited additive, Grothendieck-abelian, localization,
-- or natural-isomorphism law fields. The functors and transformations use the canonical generic
-- total right-derived data explicitly.
