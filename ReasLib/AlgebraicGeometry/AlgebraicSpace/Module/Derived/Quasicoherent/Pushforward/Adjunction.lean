/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Shift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction


/-!
# Imports for derived pullback and pushforward adjunctions

This module re-exports material on the monoidal structure of derived pullback, shifts for
derived pushforward, and the restriction of these functors to complexes with quasi-coherent
cohomology on algebraic spaces. It also re-exports general results on shifts and adjunctions
and on restricting an adjunction to full subcategories preserved by its two adjoints.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory ComplexShape ObjectProperty
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
