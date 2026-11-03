/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.TotalComposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-! # Tor-independent derived base change on algebraic spaces

A commutative square of algebraic spaces induces the unbounded derived mate
`Lg^* Rf_* ⟶ Rf'_* L(g')^*`. For a Tor-independent cartesian square with
quasi-compact and quasi-separated vertical morphism, this map is invertible on
every derived module with quasi-coherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}

variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange
